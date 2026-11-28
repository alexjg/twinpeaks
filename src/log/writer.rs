//! A writer session: extends an author's log one commit at a time, with keyless
//! two-phase signing so the key can live elsewhere.
//!
//! A session resumes from any [`Head`] (the state every holder keeps) and a
//! fresh [`SessionSeed`]. It salts position `i` with
//! `derive_subseed(64, 0, session, 0, i)`, so salts never repeat across
//! sessions even if two sessions write the same position.
use crate::block::{CoverIter, Peak};
#[cfg(verus_keep_ghost)]
use crate::block::{peak_valid, pow2, pow2_64_eq};
use crate::domain::{Domain, hash_bag, hash_leaf, hash_sign};
use crate::ggm::derive_subseed;
use crate::log::head::Head;
use crate::log::{LogProof, PeakOpening, Run};
use crate::trusted::ed25519_boundary::EdKey;
use crate::types::{Digest, Error, NodeHash, PublicKey, Seed, SessionSeed, Signature};
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// The newest block of a session's prefix cover, with its GGM seed.
///
/// Holders replace the blocks they hold inside `block` with this one seed, so
/// their salt state stays about one seed per binary digit of each session's
/// length. `block` never extends past the newest signed position.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CoverUpdate {
    pub block: Peak,
    pub seed: Seed,
}

/// A prepared signing step awaiting one Ed25519 signature over [`Prepared::message`].
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Prepared {
    expected_n: u64,
    digest: Digest,
    salt: Seed,
    next: Head,
    peak: Peak,
    left: Option<NodeHash>,
    siblings: Vec<NodeHash>,
    root: NodeHash,
    message: [u8; 32],
    cover: CoverUpdate,
}

impl Prepared {
    pub closed spec fn valid(&self) -> bool {
        &&& self.next.inv()
        &&& self.expected_n < u64::MAX
        &&& self.next.n_spec() == self.expected_n + 1
    }

    /// The 32-octet message to sign: `BLAKE3_KEYED(K_SIGN(D), root || BE8(n))`.
    pub fn message(&self) -> (out: [u8; 32]) {
        self.message
    }

    /// The bagged root the signature will cover.
    pub fn root(&self) -> (out: NodeHash) {
        self.root
    }
}

/// Output of one signing step.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Step {
    /// Proof of the new commit alone, against the new signature.
    pub proof: LogProof<Digest>,
    /// Newest block of this session's prefix cover, for holders.
    pub cover: CoverUpdate,
    /// The new bagged root.
    pub root: NodeHash,
}

/// One writer session. Never persist or share it; a new process, tab or
/// restore starts a new session with a fresh [`SessionSeed`].
pub struct Writer {
    domain: Domain,
    author: PublicKey,
    session: SessionSeed,
    session_start: u64,
    head: Head,
}

impl Writer {
    pub closed spec fn inv(&self) -> bool {
        &&& self.head.inv()
        &&& self.session_start <= self.head.n_spec()
    }

    /// Start a session that continues the log at `head`.
    pub fn resume(domain: Domain, author: PublicKey, head: Head, session: SessionSeed) -> (out: Self)
        requires head.inv(),
        ensures out.inv(),
    {
        let session_start = head.n();
        Self { domain, author, session, session_start, head }
    }

    /// The log this session has written so far.
    pub fn head(&self) -> (out: Head) {
        self.head
    }

    /// Phase 1: compute the new log and the message to sign for `digest`,
    /// without mutating `self` or touching the signing key.
    pub fn prepare(&self, digest: Digest) -> (out: Result<Prepared, Error>)
        requires self.inv(),
        ensures out is Ok ==> out->Ok_0.valid(),
    {
        let n = self.head.n();
        if n == u64::MAX {
            return Err(Error::InvalidPeak);
        }
        let session = self.session.as_seed();
        let salt = derive_subseed(64, 0, session, 0, n);
        let leaf = hash_leaf(&digest, &salt);
        let mut next = self.head;
        let siblings = next.push(leaf)?;
        let count = next.peak_count();
        if count == 0 {
            return Err(Error::InvalidPeak);
        }
        let (peak, peak_root) = next.peak(count - 1);
        let left = next.bag_range(None, 0, count - 1);
        let root = match left {
            None => peak_root,
            Some(l) => hash_bag(&l, &peak_root),
        };
        let message = hash_sign(&self.domain, &root, n + 1);

        proof { pow2_64_eq(); }
        let mut cover = CoverIter::new(self.session_start, n + 1 - self.session_start);
        let mut block = Peak { height: 0, start: n };
        while cover.rem > 0
            invariant
                (cover.pos as nat) + (cover.rem as nat) < pow2(64),
                peak_valid(block),
            decreases cover.rem,
        {
            if let Some(b) = cover.next_peak() {
                block = b;
            }
        }
        if block.height > 63 {
            return Err(Error::InvalidPeak);
        }
        let cover_seed = derive_subseed(64, 0, session, block.height, block.start);
        Ok(Prepared {
            expected_n: n,
            digest,
            salt,
            next,
            peak,
            left,
            siblings,
            root,
            message,
            cover: CoverUpdate { block, seed: cover_seed },
        })
    }

    /// Phase 2: check `signature` over the prepared message, advance the log,
    /// and emit the proof of the new commit. On error `self` is unchanged.
    #[allow(clippy::vec_init_then_push)]
    pub fn complete(&mut self, prepared: Prepared, signature: Signature) -> (out: Result<Step, Error>)
        requires
            old(self).inv(),
            prepared.valid(),
        ensures final(self).inv(),
    {
        let n = self.head.n();
        if prepared.expected_n != n || n == u64::MAX {
            return Err(Error::StalePrepared);
        }
        let key = match EdKey::from_bytes(&self.author.0) {
            Some(k) => k,
            None => return Err(Error::InvalidPublicKey),
        };
        if !key.verify_strict(&prepared.message, &signature.0) {
            return Err(Error::InvalidSignature);
        }
        if prepared.peak.start > n {
            return Err(Error::InvalidPeak);
        }
        let mut runs: Vec<Run> = Vec::with_capacity(2);
        if prepared.peak.start < n {
            runs.push(Run { hidden: true, len: n - prepared.peak.start });
        }
        runs.push(Run { hidden: false, len: 1 });
        let mut seeds = Vec::with_capacity(1);
        seeds.push(prepared.salt);
        let mut entries = Vec::with_capacity(1);
        entries.push(prepared.digest);
        let mut openings = Vec::with_capacity(1);
        openings.push(PeakOpening { runs, seeds, hashes: prepared.siblings, entries });
        let proof = LogProof {
            author: self.author,
            n: n + 1,
            left: prepared.left,
            openings,
            redacted: false,
            signature,
        };
        self.head = prepared.next;
        Ok(Step { proof, cover: prepared.cover, root: prepared.root })
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Writer {
    /// Sign `digest` with `signer` in one step.
    pub fn sign<F: FnOnce(&[u8; 32]) -> Signature>(
        &mut self,
        digest: Digest,
        signer: F,
    ) -> Result<Step, Error> {
        let prepared = self.prepare(digest)?;
        let signature = signer(&prepared.message());
        self.complete(prepared, signature)
    }
}
