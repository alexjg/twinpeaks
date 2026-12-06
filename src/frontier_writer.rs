//! The signing session without a leaf log ([`FrontierWriter`]), the layer underneath
//! [`Writer`](crate::Writer) (specification §6).
//!
//! A [`FrontierWriter`] stores only the frontier of its sequence (at most 64 subtree roots), its
//! [`RootSeed`] and the latest signature, about 3 KiB, and none of the digests it signs. It signs
//! exactly as a [`Writer`](crate::Writer) does, with the same [`FrontierWriter::step`],
//! [`FrontierWriter::prepare_step`] and [`FrontierWriter::complete_step`] and the same
//! [`PreparedStep`] and [`StepOutput`]; the [`writer`](crate::writer) module describes signing.
//!
//! Use it only when the 32 bytes per commit that a `Writer` keeps in memory matter, or when the
//! host already records the order of the session's commits. The caller then takes on two
//! things:
//!
//! - Keeping the leaf log: the session's commit digests in leaf order, each step's adopted
//!   digests (in [`StepOutput::adopted`] order) followed by its own digest.
//! - Checking compacted proofs. [`FrontierWriter::full_proof`] takes the entries from the caller
//!   and checks only their count, so run its result through
//!   [`verify_proof`](crate::verify_proof) before discarding the proofs it replaces.
//!
//! The security rules are those of a `Writer`: never persist, clone or share a
//! `FrontierWriter` or its `RootSeed`, and create a new one with a fresh random root seed in
//! every process and after every restart. The crate-level guide has a section on this layer
//! ("Advanced: memory-constrained hosts").
//!
//! # Examples
//!
//! ```
//! use ed25519_dalek::{Signer, SigningKey};
//! use twinpeaks::{
//!     Digest, Domain, FrontierWriter, IdentityResolver, PublicKey, RootSeed, Signature,
//!     verify_proof,
//! };
//!
//! let sk = SigningKey::from_bytes(&[7u8; 32]);
//! let author = PublicKey(sk.verifying_key().to_bytes());
//! let domain = Domain::from_context(b"example-v1");
//! let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([1u8; 16]));
//!
//! // The caller keeps the leaf log.
//! let mut log = Vec::new();
//!
//! // Two-phase signing, for asynchronous or hardware signers.
//! let d0 = Digest([0xAA; 32]);
//! let prepared = writer.prepare_step(&[], d0).unwrap();
//! let sig = Signature(sk.sign(prepared.message()).to_bytes());
//! let step0 = writer.complete_step(prepared, sig).unwrap();
//! log.push(d0);
//! assert_eq!(
//!     verify_proof(&domain, &step0.own_proof, &IdentityResolver).unwrap().root(),
//!     step0.own_root,
//! );
//!
//! // Adopting a concurrent commit from another writer, still with one signature.
//! let concurrent = Digest([0xBB; 32]);
//! let d1 = Digest([0xCC; 32]);
//! let step1 = writer
//!     .step(&[concurrent], d1, |msg| Signature(sk.sign(msg).to_bytes()))
//!     .unwrap();
//! log.extend_from_slice(&step1.adopted);
//! log.push(d1);
//! assert_eq!(writer.len(), 3);
//!
//! // One full-tree proof over the whole session, built from the caller's log. `full_proof`
//! // checks only the number of entries, so verify the result.
//! let full = writer.full_proof(log).unwrap();
//! assert!(full.hashes.is_empty());
//! assert_eq!(
//!     verify_proof(&domain, &full, &IdentityResolver).unwrap().root(),
//!     step1.own_root,
//! );
//! ```
#[cfg(verus_keep_ghost)]
use crate::block::spec_cover;
use crate::block::{Block, MAX_LEAVES, peaks, tree_height};
#[cfg(verus_keep_ghost)]
use crate::block::{
    block_end_excl, block_size, block_valid, pow2, pow2_64_eq, pow2_divides, pow2_mod_add,
    pow2_mod_odd_multiple, pow2_mod_weaken, pow2_mono, pow2_pos, pow2_u64_shift, spec_peaks,
    spec_peaks_len_bound, spec_step_block, spec_step_height, spec_step_height_maximal,
    spec_step_height_props, spec_tree_height, valid_tiling,
};
#[cfg(verus_keep_ghost)]
use crate::block::{peaks_extension, spec_tree_height_le_63, spec_tree_height_props};
#[cfg(verus_keep_ghost)]
use crate::domain::spec_hash_leaf;
use crate::domain::{Domain, hash_leaf, hash_node, hash_pad, hash_seq, hash_sign};
#[cfg(verus_keep_ghost)]
use crate::domain::{spec_hash_pad, spec_hash_sign};
use crate::frontier_tracker::bytes_eq;
#[cfg(verus_keep_ghost)]
use crate::frontier_tracker::verus_proofs::{
    lemma_ext_root, lemma_extension_accepted, spec_ext_fold, spec_ext_ready, spec_ext_runs,
    spec_extension_accepted, spec_hist_roots, spec_prefix_seeds_from,
};
#[cfg(verus_keep_ghost)]
use crate::frontier_tracker::verus_proofs::{lemma_feed_push, lemma_proj_push};
use crate::ggm::derive_subseed;
#[cfg(verus_keep_ghost)]
use crate::ggm::spec_derive_subseed;
use crate::merkle::MerkleStack;
#[cfg(verus_keep_ghost)]
use crate::merkle::verus_proofs::spec_proj;
#[cfg(verus_keep_ghost)]
use crate::merkle::verus_proofs::{spec_is_node, spec_node_hash, spec_node_stack};
#[cfg(verus_keep_ghost)]
use crate::merkle::{
    lemma_push_aligned, lemma_stack_single, spec_feed_blocks, spec_feed_blocks_append,
    spec_push_and_merge_tracked, stack_span, strict_height_stack,
};
use crate::proof::{PeakProof, SeedMode};
#[cfg(verus_keep_ghost)]
use crate::proof::{spec_is_full_tree, spec_is_loose_form, spec_leaf_span};
#[cfg(verus_keep_ghost)]
use crate::slice::verus_proofs::spec_hidden_frames;
#[cfg(verus_keep_ghost)]
use crate::spec::spec_unwritten_blocks;
#[cfg(verus_keep_ghost)]
use crate::spec::{abstract_peak_proof, spec_verify_proof};
use crate::trusted::ed25519_boundary::EdKey;
#[cfg(verus_keep_ghost)]
use crate::trusted::ed25519_boundary::{valid_public_key, valid_signature};
use crate::types::{Digest, Error, NodeHash, PublicKey, RootSeed, Seed, SequenceId, Signature};
use crate::verify::fold_unwritten_tail;
use alloc::vec::Vec;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/frontier_writer.rs"]
pub mod verus_proofs;
#[cfg(verus_keep_ghost)]
use verus_proofs::*;

verus! {

/// The frontier `peaks[0..len]` tiles `[0, n)` left to right with valid blocks of strictly
/// decreasing height, each starting at a multiple of twice its own size and ending by `2^63`.
/// This is the binary decomposition of `n`, the blocks of `peaks(n)`.
spec fn frontier_ok(peaks: [Block; 64], len: usize, n: u64) -> bool {
    &&& len <= 64
    &&& forall|i: int| 0 <= i < len ==> frontier_block_ok(#[trigger] peaks[i], i)
    &&& forall|i: int| 0 < i < len ==> frontier_link_ok(peaks[i - 1], #[trigger] peaks[i])
    &&& (len > 0 ==> peaks[0].start == 0)
    &&& n as nat == if len == 0 { 0 } else { block_end_excl(peaks[len - 1]) }
}

/// Block `i` of a writer frontier: valid, aligned to twice its size, ending by `2^63`, and low
/// enough that `i` taller blocks fit below height 64.
spec fn frontier_block_ok(blk: Block, i: int) -> bool {
    &&& block_valid(blk)
    &&& blk.start as nat % pow2(blk.height as nat + 1) == 0
    &&& block_end_excl(blk) <= pow2(63)
    &&& blk.height as int + i < 64
}

/// Adjacent writer frontier blocks: `next` is shorter than `prev` and starts where it ends.
spec fn frontier_link_ok(prev: Block, next: Block) -> bool {
    &&& prev.height > next.height
    &&& next.start as nat == block_end_excl(prev)
}

/// Keyless candidate step produced by [`FrontierWriter::prepare_step`], awaiting one Ed25519 signature.
///
/// Inspect [`PreparedStep::message`] to obtain the 32-octet root digest to sign, then pass this
/// value and the resulting [`Signature`] to [`FrontierWriter::complete_step`] on the writer that prepared
/// it, which rejects it if that writer has completed another step since, or if it comes from
/// another writer (another sequence ID or domain). Dropping a `PreparedStep` leaves the
/// [`FrontierWriter`] at its prior state.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct PreparedStep {
    expected_n: u64,
    /// The writer's frontier after this step.
    next: Frontier,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
    root: NodeHash,
    message: [u8; 32],
    own_digest: Digest,
    adopted: Vec<Digest>,
    own_left_hashes: Vec<NodeHash>,
    own_seed: Seed,
    extra_seeds: Vec<Seed>,
    /// Sequence ID and domain of the writer that prepared the step, checked by
    /// [`FrontierWriter::complete_step`].
    seq_id: SequenceId,
    domain: Domain,
    /// The writer the step was prepared on (verification only; absent from the Cargo build).
    #[cfg(verus_keep_ghost)]
    origin: Ghost<FrontierWriter>,
}

/// What [`PreparedStep::prepared_by`] says about the fields of a prepared step.
#[verifier::opaque]
spec fn prepared_parts(
    w: FrontierWriter,
    expected_n: u64,
    next: Frontier,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
    root: NodeHash,
    message: [u8; 32],
    own_digest: Digest,
    adopted: Seq<Digest>,
    own_left: Seq<NodeHash>,
    own_seed: Seed,
    extra: Seq<Seed>,
) -> bool {
    let n = w.frontier.n as nat;
    let m = next.n as nat;
    let kr = Seed(w.root_seed.bytes_spec());
    let ds = adopted.push(own_digest);
    let fs = spec_root_seeds(w.seq_id, kr, m);
    let g = spec_ext_fold(w.seq_id, w.roots_spec(), n, m, fs, ds, pad, unwritten);
    let ps = spec_peaks(m);
    let k = (m - 1) as nat;
    let split = spec_ext_split(n, m);
    &&& expected_n == w.frontier.n
    &&& m == n + adopted.len() + 1
    &&& height as nat == spec_tree_height(m)
    &&& spec_ext_ready(w.roots_spec(), n, m, ds, pad, height, unwritten, split)
    &&& message == spec_hash_sign(w.domain, root, w.seq_id, height)
    &&& spec_feed_blocks(
        Seq::empty(),
        Seq::new(ps.len(), |j: int| (ps[j].height, spec_node_hash(g, ps[j])))
            + spec_unwritten_blocks(pad, spec_cover(m, unwritten as nat)),
    ) == seq![(height, root)]
    &&& own_left.len() == spec_peaks(k).len()
    &&& forall|j: int| 0 <= j < spec_peaks(k).len() ==> spec_is_node(
        g, pow2(height as nat), (spec_peaks(k)[j], #[trigger] own_left[j]))
    &&& own_seed == fs[ps.len() - 1]
    &&& extra == fs.subrange(split, ps.len() - 1)
    &&& pad == (if unwritten > 0 { Some(spec_hash_pad(kr.0, next.n)) } else { None })
    &&& next.history@ == w.frontier.history@ + ds
    &&& next.gseq@ == w.seq_id
    &&& next.gkr@ == kr
    &&& next.ok@ == w.tracks_history()
}

impl PreparedStep {
    /// Invariant established by [`FrontierWriter::prepare_step`] and preserved because the fields are
    /// private: the next frontier is `peaks(next_n)` and the tree geometry fits it.
    #[verifier::type_invariant]
    closed spec fn valid(self) -> bool {
        &&& self.next.n >= 1
        &&& self.next.n <= MAX_LEAVES
        &&& self.height < 64
        &&& (self.unwritten as nat) < pow2(self.height as nat)
        &&& (self.next.n as nat) + (self.unwritten as nat) == pow2(self.height as nat)
        &&& frontier_ok(self.next.peaks, self.next.len, self.next.n)
        &&& frontier_blocks(self.next.peaks, self.next.len, self.next.n as nat)
        &&& frontier_hist_ok(self.next)
        &&& self.prepared_by(self.origin@)
        &&& self.seq_id == self.origin@.seq_id
        &&& self.domain == self.origin@.domain
    }

    /// The sequence ID of the writer that prepared the step.
    pub closed spec fn seq_id_spec(&self) -> SequenceId {
        self.seq_id
    }

    /// The domain of the writer that prepared the step.
    pub closed spec fn domain_spec(&self) -> Domain {
        self.domain
    }

    /// The step was prepared on a writer with the root seed and frontier of `w`: the condition a
    /// matching sequence ID, domain and count leave open (the sequence ID is a hash of the root
    /// seed, and a root seed is never reused across writers).
    pub closed spec fn same_origin(&self, w: FrontierWriter) -> bool {
        &&& self.origin@.root_seed == w.root_seed
        &&& self.origin@.frontier == w.frontier
    }

    pub closed spec fn message_spec(&self) -> [u8; 32] {
        self.message
    }

    pub closed spec fn expected_len_spec(&self) -> u64 {
        self.expected_n
    }

    pub closed spec fn next_len_spec(&self) -> u64 {
        self.next.n
    }

    /// The candidate root this step signs.
    pub closed spec fn root_spec(&self) -> NodeHash {
        self.root
    }

    /// The tree height of this step.
    pub closed spec fn height_spec(&self) -> u8 {
        self.height
    }

    /// The adopted digests of this step, in leaf order.
    pub closed spec fn adopted_spec(&self) -> Seq<Digest> {
        self.adopted@
    }

    /// The writer's own digest of this step.
    pub closed spec fn own_spec(&self) -> Digest {
        self.own_digest
    }

    /// `self` was prepared by [`FrontierWriter::prepare_step`] on `w`: it extends `w`'s frontier by
    /// `adopted_spec()` and `own_spec()` with salts and seeds derived from `w`'s root seed, its
    /// root is the root of the resulting tree (stored frontier of `w`, new leaves, padding), and
    /// its message is the signing message of that root under `w`'s domain and sequence ID.
    pub closed spec fn prepared_by(&self, w: FrontierWriter) -> bool {
        prepared_parts(
            w, self.expected_n, self.next, self.height, self.unwritten, self.pad, self.root, self.message,
            self.own_digest, self.adopted@, self.own_left_hashes@, self.own_seed, self.extra_seeds@,
        )
    }

    /// Return the 32-octet domain-separated root message
    /// (`BLAKE3_KEYED(K_SIGN(domain), root || seq_id || BE1(height))`, specification §3.4) to sign
    /// with the author's Ed25519 signing key.
    pub fn message(&self) -> (out: &[u8; 32])
        ensures *out == self.message_spec(),
    {
        &self.message
    }

    /// Return the binary Merkle tree height `H = ceil_log2(next_n)` after this step.
    pub fn height(&self) -> (out: u8)
        ensures out == self.height_spec(),
    {
        self.height
    }

    /// Return the candidate sequence Merkle root `R_{next_n}` authenticated by [`PreparedStep::message`].
    pub fn root(&self) -> (out: NodeHash)
        ensures out == self.root_spec(),
    {
        self.root
    }
}

/// Output emitted by [`FrontierWriter::complete_step`] and [`FrontierWriter::step`].
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct StepOutput {
    /// The loose proof ([`SeedMode::LooseStep`]) for the writer's own digest at leaf
    /// `k = next_n - 1`, carrying `popcount(k)` left-sibling hashes, one step seed, and the
    /// pad `pad_{next_n}` when `next_n` is not a power of two.
    pub own_proof: PeakProof<Digest>,
    /// Sequence Merkle root `R_{k + 1}` after appending `adopted` and `own`.
    pub own_root: NodeHash,
    /// The digests adopted in this step, in leaf order (empty for a plain step). A receiver passes
    /// these to [`FrontierTracker::admit_step`](crate::FrontierTracker::admit_step).
    pub adopted: Vec<Digest>,
    /// Extra 16-octet GGM seeds for the newly completed frontier blocks of `peaks(k + 1)` before
    /// `step_block(k + 1)` (empty when `adopted` is empty; at most `floor_log2(m) + 1` for `m`
    /// adopted digests). Adoption needs no extra signature, only these seeds, which a receiver
    /// also passes to `admit_step`.
    pub extra_seeds: Vec<Seed>,
}

/// A writer's leaf count `n` and its frontier `peaks(n)`: the blocks `peaks[0..len]` and their
/// Merkle roots `roots[0..len]`.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
struct Frontier {
    n: u64,
    peaks: [Block; 64],
    roots: [NodeHash; 64],
    len: usize,
    /// The digests of the leaves `[0, n)`, in order (verification only; absent from the Cargo
    /// build).
    #[cfg(verus_keep_ghost)]
    history: Ghost<Seq<Digest>>,
    /// The sequence ID and root seed the leaves were salted with, and whether `roots` are the
    /// node hashes of the tree over `history` under them (verification only).
    #[cfg(verus_keep_ghost)]
    gseq: Ghost<SequenceId>,
    #[cfg(verus_keep_ghost)]
    gkr: Ghost<Seed>,
    #[cfg(verus_keep_ghost)]
    ok: Ghost<bool>,
}

/// When `f.ok`, `f.history` holds the `f.n` digests written so far and the frontier roots are the
/// node hashes of the blocks of `peaks(n)` over the full tree of `f.history`.
#[verifier::opaque]
spec fn frontier_hist_ok(f: Frontier) -> bool {
    f.ok@ ==> {
        &&& f.history@.len() == f.n as nat
        &&& (f.n > 0 ==> forall|j: int| 0 <= j < f.len ==> f.roots[j]
            == spec_node_hash(spec_hist_fold(f.gseq@, f.gkr@, f.history@), #[trigger] spec_peaks(f.n as nat)[j]))
    }
}

/// Ephemeral in-memory signing state for one writer sequence, without a leaf log.
///
/// Stores the frontier (at most 64 subtree roots, the blocks of `peaks(n)`) and the latest
/// step's signature alongside the sequence's secret [`RootSeed`], about 3 KiB in all, and no
/// digests ([`Writer`](crate::Writer) adds them; see the
/// [module documentation](crate::frontier_writer)). It deliberately implements neither `Clone`
/// nor serialization traits: never persist or share a `FrontierWriter` across processes. When
/// loose proof size (`popcount(k)` hashes) exceeds an embedding's threshold or
/// [`FrontierWriter::prepare_step`] returns [`Error::SequenceFull`], rotate to a fresh
/// `FrontierWriter` with a new random `RootSeed`.
pub struct FrontierWriter {
    domain: Domain,
    author: PublicKey,
    root_seed: RootSeed,
    seq_id: SequenceId,
    frontier: Frontier,
    /// Signature of the latest completed step (all zero before the first step).
    latest_sig: Signature,
}

/// Merging the top frontier block with the equal-height block `cur` that follows it stays within
/// `2^63` leaves, yields a valid block, and leaves a frontier for `[0, top.start)` below it.
proof fn lemma_frontier_merge(peaks: [Block; 64], len: usize, cur: Block)
    requires
        frontier_ok(peaks, len, cur.start),
        len > 0,
        peaks[len - 1].height == cur.height,
        block_valid(cur),
        block_end_excl(cur) <= pow2(63),
    ensures
        cur.height < 63,
        block_valid(Block { height: (cur.height + 1) as u8, start: peaks[len - 1].start }),
        block_end_excl(Block { height: (cur.height + 1) as u8, start: peaks[len - 1].start })
            == block_end_excl(cur),
        block_end_excl(cur) <= pow2(63),
        frontier_ok(peaks, (len - 1) as usize, peaks[len - 1].start),
        len - 1 > 0 ==> peaks[len - 2].height >= cur.height + 1,
{
    let h = cur.height as nat;
    let top = peaks[len - 1];
    assert(frontier_block_ok(top, len - 1));
    pow2_64_eq();
    assert(pow2(64) == 2 * pow2(63));
    if h >= 63 {
        // The top block would end at `2^63` or later, leaving no room for `cur`.
        pow2_mono(63, h);
        pow2_pos(h);
        assert(false);
    }
    assert(pow2(h + 1) == 2 * pow2(h));
    if len - 1 > 0 {
        assert(frontier_link_ok(peaks[len - 2], peaks[len - 1]));
    } else {
        assert(top.start == 0);
    }
}

/// After merging, the block `cur` sits directly above a strictly taller top block (if any): there
/// is room for it, and it starts at a multiple of twice its size.
proof fn lemma_frontier_room(peaks: [Block; 64], len: usize, cur: Block)
    requires
        frontier_ok(peaks, len, cur.start),
        len > 0 ==> peaks[len - 1].height > cur.height,
        block_valid(cur),
    ensures
        len < 64,
        cur.height as int + len < 64,
        cur.start as nat % pow2(cur.height as nat + 1) == 0,
{
    let c1 = cur.height as nat + 1;
    if len > 0 {
        let top = peaks[len - 1];
        assert(frontier_block_ok(top, len - 1));
        pow2_mod_weaken(top.start as nat, top.height as nat + 1, c1);
        pow2_divides(c1, top.height as nat);
        pow2_mod_add(top.start as nat, pow2(top.height as nat), c1);
    } else {
        pow2_pos(c1);
        assert(0nat % pow2(c1) == 0);
    }
}

/// Pushing `cur` (placed by [`lemma_frontier_room`]) onto a frontier for `[0, cur.start)` gives a
/// frontier for `[0, end(cur))`.
proof fn lemma_frontier_push(pre: [Block; 64], post: [Block; 64], len: usize, cur: Block)
    requires
        frontier_ok(pre, len, cur.start),
        len < 64,
        len > 0 ==> pre[len - 1].height > cur.height,
        block_valid(cur),
        cur.start as nat % pow2(cur.height as nat + 1) == 0,
        cur.height as int + len < 64,
        block_end_excl(cur) <= pow2(63),
        post[len as int] == cur,
        forall|i: int| 0 <= i < len ==> post[i] == pre[i],
    ensures
        frontier_ok(post, (len + 1) as usize, block_end_excl(cur) as u64),
{
    pow2_64_eq();
    assert(frontier_block_ok(post[len as int], len as int));
    assert forall|i: int| 0 <= i < len + 1 implies frontier_block_ok(#[trigger] post[i], i) by {
        if i < len {
            assert(post[i] == pre[i]);
            assert(frontier_block_ok(pre[i], i));
        }
    };
    assert forall|i: int| 0 < i < len + 1 implies frontier_link_ok(post[i - 1], #[trigger] post[i]) by {
        assert(post[i - 1] == pre[i - 1]);
        if i < len {
            assert(post[i] == pre[i]);
            assert(frontier_link_ok(pre[i - 1], pre[i]));
        }
    };
    if len > 0 {
        assert(post[0] == pre[0]);
    }
    assert((block_end_excl(cur) as u64) as nat == block_end_excl(cur));
}

/// The blocks of a writer frontier, as a sequence, are valid and linked end to start with
/// strictly decreasing heights, from `0` to `n`.
proof fn lemma_frontier_seq(peaks: [Block; 64], len: usize, n: u64)
    requires frontier_ok(peaks, len, n),
    ensures
        ({
            let bs = peaks@.take(len as int);
            &&& bs.len() == len
            &&& forall|i: int| 0 <= i < bs.len() ==> block_valid(#[trigger] bs[i])
            &&& forall|i: int| 0 < i < bs.len() ==> (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1])
            &&& forall|i: int| 0 <= i < bs.len() - 1 ==> (#[trigger] bs[i]).height > bs[i + 1].height
            &&& (bs.len() > 0 ==> bs[0].start == 0 && block_end_excl(bs[bs.len() - 1]) == n as nat)
            &&& (bs.len() == 0 ==> n == 0)
        }),
{
    let bs = peaks@.take(len as int);
    assert forall|i: int| 0 <= i < bs.len() implies block_valid(#[trigger] bs[i]) by {
        assert(frontier_block_ok(peaks[i], i));
    }
    assert forall|i: int| 0 < i < bs.len() implies (#[trigger] bs[i]).start as nat == block_end_excl(bs[i - 1]) by {
        assert(frontier_link_ok(peaks[i - 1], peaks[i]));
    }
    assert forall|i: int| 0 <= i < bs.len() - 1 implies (#[trigger] bs[i]).height > bs[i + 1].height by {
        assert(frontier_link_ok(peaks[i], peaks[i + 1]));
    }
}

/// A writer frontier for `[0, n)` is `peaks(n)`.
proof fn lemma_frontier_peaks(peaks: [Block; 64], len: usize, n: u64)
    requires frontier_ok(peaks, len, n),
    ensures
        peaks@.take(len as int) == spec_peaks(n as nat),
        len as nat == spec_peaks(n as nat).len(),
        forall|j: int| 0 <= j < len ==> peaks[j] == #[trigger] spec_peaks(n as nat)[j],
{
    let bs = peaks@.take(len as int);
    lemma_frontier_seq(peaks, len, n);
    lemma_seq_is_peaks(bs, n as nat);
    assert forall|j: int| 0 <= j < len implies peaks[j] == #[trigger] spec_peaks(n as nat)[j] by {
        assert(bs[j] == peaks[j]);
    }
}

/// The last block of a writer frontier for `[0, n)`, `n >= 1`, is `step_block(n)`.
proof fn lemma_frontier_last(peaks: [Block; 64], len: usize, n: u64)
    requires
        frontier_ok(peaks, len, n),
        n >= 1,
    ensures
        len > 0,
        peaks[len - 1] == spec_step_block(n as nat),
{
    let l = peaks[len - 1];
    assert(frontier_block_ok(l, len - 1));
    lemma_last_block_is_step(l, n);
}

/// A valid block ending at `n` and starting at a multiple of twice its size is `step_block(n)`.
proof fn lemma_last_block_is_step(l: Block, n: u64)
    requires
        block_valid(l),
        l.start as nat % pow2(l.height as nat + 1) == 0,
        block_end_excl(l) == n as nat,
    ensures
        l == spec_step_block(n as nat),
{
    let h = l.height as nat;
    pow2_pos(h);
    pow2_mod_weaken(l.start as nat, h + 1, h);
    assert(pow2(h) % pow2(h) == 0) by (nonlinear_arith) requires pow2(h) >= 1;
    pow2_mod_add(l.start as nat, pow2(h), h);
    pow2_mod_odd_multiple(l.start as nat, h);
    spec_step_height_maximal(n as nat, n as nat, h);
    spec_step_height_props(n as nat, n as nat);
    let sh = spec_step_height(n as nat, n as nat);
    if sh > h {
        pow2_mod_weaken(n as nat, sh, h + 1);
        assert(false);
    }
}


/// The positioned frames `(peaks[i], roots[i])` of a writer frontier, `i < len`.
spec fn spec_wframes(peaks: [Block; 64], roots: [NodeHash; 64], len: nat) -> Seq<(Block, NodeHash)> {
    Seq::new(len, |i: int| (peaks[i], roots[i]))
}

/// The frontier `peaks[0..len]` is `peaks(m)`.
#[verifier::opaque]
spec fn frontier_blocks(peaks: [Block; 64], len: usize, m: nat) -> bool {
    &&& len as nat == spec_peaks(m).len()
    &&& forall|j: int| 0 <= j < len ==> peaks[j] == #[trigger] spec_peaks(m)[j]
}

/// The frontier is `peaks(m)` and its roots are the node hashes of its blocks over `g`.
#[verifier::opaque]
spec fn frontier_nodes(peaks: [Block; 64], roots: [NodeHash; 64], len: usize, g: Seq<(Block, NodeHash)>, m: nat) -> bool {
    &&& frontier_blocks(peaks, len, m)
    &&& spec_proj(spec_wframes(peaks, roots, len as nat))
        == Seq::new(spec_peaks(m).len(), |j: int| (spec_peaks(m)[j].height, spec_node_hash(g, spec_peaks(m)[j])))
}

/// The writer frontier is a node stack of `g` spanning `[0, span)`.
#[verifier::opaque]
spec fn wstack(g: Seq<(Block, NodeHash)>, total: nat, peaks: [Block; 64], roots: [NodeHash; 64], len: usize, span: nat) -> bool {
    &&& spec_node_stack(g, total, spec_wframes(peaks, roots, len as nat))
    &&& stack_span(spec_proj(spec_wframes(peaks, roots, len as nat))) == span
}

/// The stored frontier of a writer is a node stack of the extension fold of a step.
proof fn lemma_wstack_initial(
    seq_id: SequenceId,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    fs: Seq<Seed>,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    peaks: [Block; 64],
    wroots: [NodeHash; 64],
    len: usize,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        spec_wframes(peaks, wroots, len as nat) == spec_hidden_frames(spec_peaks(n), roots),
    ensures
        wstack(spec_ext_fold(seq_id, roots, n, m, fs, ds, pad, u), pow2(height as nat), peaks, wroots, len, n),
{
    reveal(wstack);
    lemma_writer_initial_stack(seq_id, roots, n, m, fs, ds, pad, height, u, split);
}

/// Pushing the writer's leaf `l` keeps the frontier a node stack.
proof fn lemma_wstack_push(
    seq_id: SequenceId,
    kr: Seed,
    roots: Seq<NodeHash>,
    n: nat,
    m: nat,
    ds: Seq<Digest>,
    pad: Option<Seed>,
    height: u8,
    u: u64,
    split: int,
    p0: [Block; 64],
    r0: [NodeHash; 64],
    len0: usize,
    p1: [Block; 64],
    r1: [NodeHash; 64],
    len1: usize,
    l: nat,
    lh: NodeHash,
)
    requires
        spec_ext_ready(roots, n, m, ds, pad, height, u, split),
        n <= l < m,
        wstack(spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, pad, u), pow2(height as nat), p0, r0, len0, l),
        spec_wframes(p1, r1, len1 as nat) == spec_push_and_merge_tracked(
            spec_wframes(p0, r0, len0 as nat), Seq::empty(), Block { height: 0, start: l as u64 }, lh).0,
        lh == spec_hash_leaf(ds[l - n], spec_derive_subseed(seq_id, 64, 0, kr, 0, l), seq_id),
    ensures
        wstack(spec_ext_fold(seq_id, roots, n, m, spec_root_seeds(seq_id, kr, m), ds, pad, u), pow2(height as nat), p1, r1, len1, l + 1),
{
    reveal(wstack);
    lemma_writer_push_node(seq_id, kr, roots, n, m, ds, pad, height, u, split, spec_wframes(p0, r0, len0 as nat), l, lh);
}

/// A writer frontier for `[0, m)` that is a node stack of `g` is `peaks(m)` with node hashes.
proof fn lemma_frontier_nodes(peaks: [Block; 64], roots: [NodeHash; 64], len: usize, g: Seq<(Block, NodeHash)>, total: nat, m: u64)
    requires
        frontier_ok(peaks, len, m),
        wstack(g, total, peaks, roots, len, m as nat),
    ensures
        frontier_nodes(peaks, roots, len, g, m as nat),
        forall|j: int| 0 <= j < len ==> spec_is_node(g, total, (#[trigger] spec_peaks(m as nat)[j], roots[j])),
{
    reveal(frontier_nodes);
    reveal(frontier_blocks);
    reveal(wstack);
    lemma_frontier_peaks(peaks, len, m);
    let fr = spec_wframes(peaks, roots, len as nat);
    let ps = spec_peaks(m as nat);
    assert forall|j: int| 0 <= j < len implies spec_is_node(g, total, (#[trigger] ps[j], roots[j])) by {
        assert(fr[j] == (peaks[j], roots[j]));
    }
    assert(spec_proj(fr) =~= Seq::new(ps.len(), |j: int| (ps[j].height, spec_node_hash(g, ps[j]))));
}

/// A step prepared on a writer is prepared on any writer with the same domain, sequence ID,
/// root seed and frontier.
proof fn lemma_prepared_by_transfer(ps: PreparedStep, w: FrontierWriter)
    requires
        ps.prepared_by(ps.origin@),
        ps.origin@.domain == w.domain,
        ps.origin@.seq_id == w.seq_id,
        ps.same_origin(w),
    ensures
        ps.prepared_by(w),
{
    reveal(prepared_parts);
    assert(ps.origin@.roots_spec() == w.roots_spec());
    assert(ps.origin@.tracks_history() == w.tracks_history());
}

/// The shape of a prepared step: its count extends its origin's by the adopted digests and the
/// own digest, its height is minimal, and the own leaf's left-sibling hashes are one per block of
/// `peaks(next_n - 1)`.
proof fn lemma_step_shape(ps: PreparedStep)
    requires
        ps.valid(),
    ensures
        ps.next.n as nat == ps.expected_n as nat + ps.adopted@.len() + 1,
        ps.height as nat == spec_tree_height(ps.next.n as nat),
        ps.own_left_hashes@.len() == spec_peaks((ps.next.n - 1) as nat).len(),
        ps.next.n == 1 ==> ps.own_left_hashes@.len() == 0,
{
    reveal(prepared_parts);
    assert(spec_peaks(0) =~= Seq::<Block>::empty());
}

/// A step prepared on `w` and completed with a valid signature yields a loose-step proof and an
/// extension witness that the specification accepts with the step's root.
proof fn lemma_step_accepted(w: FrontierWriter, ps: PreparedStep, own_proof: PeakProof<Digest>)
    requires
        ps.prepared_by(w),
        ps.valid(),
        own_proof.author == w.author,
        own_proof.seq_id == w.seq_id,
        own_proof.height == ps.height,
        own_proof.unwritten == ps.unwritten,
        own_proof.pad == ps.pad,
        own_proof.first_hidden == (ps.next.n > 1),
        own_proof.run_lengths@ == spec_ext_runs((ps.next.n - 1) as nat, ps.next.n as nat),
        own_proof.seed_mode == SeedMode::LooseStep,
        own_proof.seeds@ == seq![ps.own_seed],
        own_proof.hashes@ == ps.own_left_hashes@,
        own_proof.entries@ == seq![ps.own_digest],
        valid_public_key(w.author.0),
        valid_signature(w.author.0, ps.message@, own_proof.signature.0),
    ensures
        spec_verify_proof(w.domain, abstract_peak_proof(&own_proof, own_proof.entries@)) == Some(ps.root),
        spec_extension_accepted(
            w.domain, &own_proof, ps.root, w.frontier.n as nat, w.roots_spec(),
            ps.adopted@.push(ps.own_digest),
            spec_root_seeds(w.seq_id, Seed(w.root_seed.bytes_spec()), ps.next.n as nat),
        ),
        ps.extra_seeds@.push(ps.own_seed) == spec_root_seeds(w.seq_id, Seed(w.root_seed.bytes_spec()), ps.next.n as nat)
            .skip(spec_ext_split(w.frontier.n as nat, ps.next.n as nat)),
{
    reveal(prepared_parts);
    let n = w.frontier.n as nat;
    let m = ps.next.n as nat;
    let kr = Seed(w.root_seed.bytes_spec());
    let fs = spec_root_seeds(w.seq_id, kr, m);
    let ds = ps.adopted@.push(ps.own_digest);
    let split = spec_ext_split(n, m);
    let roots = w.roots_spec();
    let pk = spec_peaks(m);
    lemma_ext_root(w.seq_id, roots, n, m, fs, ds, ps.pad, ps.height, ps.unwritten, split, ps.root);
    lemma_frontier_peaks(ps.next.peaks, ps.next.len, ps.next.n);
    lemma_frontier_last(ps.next.peaks, ps.next.len, ps.next.n);
    assert(pk[pk.len() - 1] == ps.next.peaks[ps.next.len - 1]);
    assert(ds[m - n - 1] == ps.own_digest);
    lemma_loose_accepted(w.domain, &own_proof, ps.root, roots, n, m, fs, ds, split);
    lemma_extension_accepted(w.domain, &own_proof, ps.root, roots, n, m, fs, ds, split);
    assert(fs.subrange(split, pk.len() - 1).push(fs[pk.len() - 1]) =~= fs.skip(split));
}

/// The specification (§5) accepts what a completed step emits: the loose-step proof `o.own_proof`
/// (its single entry `own`) with root `o.own_root`, and the extension witness of the step from
/// `old_len` leaves with the stored roots `old_roots`, revealing `o.adopted` then `own`, with
/// seeds derived from `seeds` (the new frontier's seeds); and the extra seeds followed by the
/// step seed are `seeds` from the first block that ends after `old_len`.
#[verifier::opaque]
pub open spec fn spec_step_accepted(
    domain: Domain,
    o: StepOutput,
    old_len: nat,
    old_roots: Seq<NodeHash>,
    own: Digest,
    seeds: Seq<Seed>,
    new_len: nat,
) -> bool {
    &&& o.own_proof.entries@ == seq![own]
    &&& spec_verify_proof(domain, abstract_peak_proof(&o.own_proof, o.own_proof.entries@)) == Some(o.own_root)
    &&& spec_extension_accepted(domain, &o.own_proof, o.own_root, old_len, old_roots, o.adopted@.push(own), seeds)
    &&& o.extra_seeds@.push(o.own_proof.seeds@[0]) == seeds.skip(spec_ext_split(old_len, new_len))
}

/// [`lemma_step_accepted`] stated over the output and the writer after the step, in the terms of
/// [`FrontierWriter::complete_step`]'s postcondition.
proof fn lemma_step_output(w: FrontierWriter, ps: PreparedStep, o: StepOutput, w2: FrontierWriter)
    requires
        ps.prepared_by(w),
        ps.valid(),
        o.own_proof.author == w.author,
        o.own_proof.seq_id == w.seq_id,
        o.own_proof.height == ps.height,
        o.own_proof.unwritten == ps.unwritten,
        o.own_proof.pad == ps.pad,
        o.own_proof.first_hidden == (ps.next.n > 1),
        o.own_proof.run_lengths@ == spec_ext_runs((ps.next.n - 1) as nat, ps.next.n as nat),
        o.own_proof.seed_mode == SeedMode::LooseStep,
        o.own_proof.seeds@ == seq![ps.own_seed],
        o.own_proof.hashes@ == ps.own_left_hashes@,
        o.own_proof.entries@ == seq![ps.own_digest],
        valid_public_key(w.author.0),
        valid_signature(w.author.0, ps.message@, o.own_proof.signature.0),
        o.own_root == ps.root,
        o.adopted == ps.adopted,
        o.extra_seeds == ps.extra_seeds,
        w2.seq_id == w.seq_id,
        w2.root_seed == w.root_seed,
        w2.frontier.n == ps.next.n,
    ensures
        o.own_root == ps.root_spec(),
        o.adopted@ == ps.adopted_spec(),
        spec_step_accepted(
            w.domain_spec(), o, w.len_spec() as nat, w.roots_spec(), ps.own_spec(),
            w2.prefix_seeds_spec(), w2.len_spec() as nat,
        ),
        o.extra_seeds@.push(o.own_proof.seeds@[0]) == spec_root_seeds(w.seq_id, Seed(w.root_seed.bytes_spec()),
            w2.frontier.n as nat).skip(spec_ext_split(w.frontier.n as nat, w2.frontier.n as nat)),
{
    reveal(spec_step_accepted);
    lemma_step_accepted(w, ps, o.own_proof);
    assert(w2.prefix_seeds_spec() =~= spec_root_seeds(w.seq_id, Seed(w.root_seed.bytes_spec()), ps.next.n as nat));
}

/// After a step prepared on `w` completes, the writer's history is extended by the step's
/// digests and, if `w` tracked its history, the new writer does too, its tree root is the step's
/// root, and its latest signature is valid for it.
proof fn lemma_step_hist_output(w: FrontierWriter, ps: PreparedStep, o: StepOutput, w2: FrontierWriter, sig: Signature)
    requires
        frontier_hist_ok(w.frontier),
        ps.prepared_by(w),
        ps.valid(),
        valid_public_key(w.author.0),
        valid_signature(w.author.0, ps.message@, sig.0),
        w2.frontier == ps.next,
        w2.latest_sig == sig,
        w2.domain == w.domain,
        w2.author == w.author,
        w2.seq_id == w.seq_id,
        w2.root_seed == w.root_seed,
        o.own_root == ps.root,
        o.adopted == ps.adopted,
    ensures
        w2.history_spec() == w.history_spec() + o.adopted@.push(ps.own_spec()),
        w.tracks_history() ==> {
            &&& w2.tracks_history()
            &&& w2.tree_root_spec() == o.own_root
            &&& w2.latest_signed_spec()
        },
{
    reveal(prepared_parts);
    if w.tracks_history() {
        reveal(frontier_hist_ok);
        let n = w.frontier.n as nat;
        let m = ps.next.n as nat;
        let kr = Seed(w.root_seed.bytes_spec());
        let ds = ps.adopted@.push(ps.own_digest);
        let fs = spec_root_seeds(w.seq_id, kr, m);
        let split = spec_ext_split(n, m);
        let roots = w.roots_spec();
        pow2_64_eq();
        pow2_u64_shift(63);
        assert(ps.unwritten == spec_hist_unwritten(m) as u64);
        assert(ps.pad == spec_hist_pad(kr, m));
        assert(ps.height == spec_tree_height(m) as u8);
        lemma_ext_root(w.seq_id, roots, n, m, fs, ds, ps.pad, ps.height, ps.unwritten, split, ps.root);
        assert(n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
            ==> roots[j] == spec_node_hash(spec_hist_fold(w.seq_id, kr, w.frontier.history@), #[trigger] spec_peaks(n)[j]));
        lemma_step_history(w.seq_id, kr, w.frontier.history@, roots, n, m, ds, split);
    }
}

/// The history clause of the writer's type invariant, on its own.
proof fn lemma_writer_hist_ok(tracked w: &FrontierWriter)
    ensures frontier_hist_ok(w.frontier),
{
    use_type_invariant(w);
}

/// [`lemma_full_accepted`] for the proof [`FrontierWriter::full_proof`] returns.
proof fn lemma_full_output<R>(w: FrontierWriter, p: PeakProof<R>)
    requires
        w.inv(),
        w.tracks_history(),
        w.latest_signed_spec(),
        w.frontier.n > 0,
        spec_is_full_tree(&p, w.frontier.n),
        p.author == w.author,
        p.seq_id == w.seq_id,
        p.seeds@ == w.prefix_seeds_spec(),
        p.pad == w.pad_spec(),
        p.signature == w.latest_sig,
    ensures
        spec_verify_proof(w.domain, abstract_peak_proof(&p, w.history_spec())) == Some(w.tree_root_spec()),
{
    reveal(frontier_hist_ok);
    let n = w.frontier.n as nat;
    let kr = Seed(w.root_seed.bytes_spec());
    let hist = w.frontier.history@;
    pow2_64_eq();
    pow2_u64_shift(63);
    assert(p.seeds@ =~= spec_root_seeds(w.seq_id, kr, n));
    assert(p.pad == spec_hist_pad(kr, n));
    lemma_full_accepted(w.domain, &p, w.seq_id, kr, hist);
}

/// Push one leaf `(Block { height: 0, start: idx }, leaf_hash)` onto a writer frontier stack,
/// merging equal-height twin blocks. On a frontier for `[0, idx)` this never fails.
#[verifier::spinoff_prover]
fn writer_push_leaf(
    peaks: &mut [Block; 64],
    roots: &mut [NodeHash; 64],
    len: &mut usize,
    idx: u64,
    leaf_hash: NodeHash,
) -> (out: Result<(), Error>)
    requires
        frontier_ok(*old(peaks), *old(len), idx),
        idx < MAX_LEAVES,
    ensures
        out is Ok,
        frontier_ok(*final(peaks), *final(len), (idx + 1) as u64),
        spec_wframes(*final(peaks), *final(roots), *final(len) as nat) == spec_push_and_merge_tracked(
            spec_wframes(*old(peaks), *old(roots), *old(len) as nat),
            Seq::empty(),
            Block { height: 0, start: idx },
            leaf_hash,
        ).0,
{
    proof {
        pow2_u64_shift(63);
        pow2_64_eq();
        assert(pow2(1) == 2 * pow2(0));
    }
    let ghost target = spec_push_and_merge_tracked(
        spec_wframes(*peaks, *roots, *len as nat),
        Seq::empty(),
        Block { height: 0, start: idx },
        leaf_hash,
    ).0;
    let ghost mut rec: Seq<(Block, NodeHash)> = Seq::empty();
    let mut cur_blk = Block { height: 0, start: idx };
    let mut cur_root = leaf_hash;
    while *len > 0 && peaks[*len - 1].height == cur_blk.height
        invariant
            frontier_ok(*peaks, *len, cur_blk.start),
            *peaks == *old(peaks),
            *roots == *old(roots),
            idx as nat + 1 <= pow2(63),
            block_valid(cur_blk),
            block_end_excl(cur_blk) == idx as nat + 1,
            *len > 0 ==> peaks[*len - 1].height >= cur_blk.height,
            spec_push_and_merge_tracked(spec_wframes(*peaks, *roots, *len as nat), rec, cur_blk, cur_root).0
                == target,
        decreases *len,
    {
        let top_idx = *len - 1;
        proof { lemma_frontier_merge(*peaks, *len, cur_blk); }
        if cur_blk.height >= 63 {
            return Err(Error::InvalidGeometry);
        }
        let left_blk = peaks[top_idx];
        let left_root = roots[top_idx];
        let next_h = cur_blk.height + 1;
        let next_blk = match Block::new(next_h, left_blk.start) {
            Some(blk) => blk,
            None => return Err(Error::InvalidGeometry),
        };
        proof {
            let fr = spec_wframes(*peaks, *roots, *len as nat);
            assert(fr.last() == (left_blk, left_root));
            assert(fr.drop_last() =~= spec_wframes(*peaks, *roots, top_idx as nat));
            rec = rec.push((cur_blk, cur_root));
        }
        *len = top_idx;
        cur_blk = next_blk;
        cur_root = hash_node(&left_root, &cur_root);
    }
    let ghost pre = *peaks;
    let ghost pre_fr = spec_wframes(*peaks, *roots, *len as nat);
    proof {
        if *len > 0 {
            assert(pre_fr.last() == (peaks[*len - 1], roots[*len - 1]));
        } else {
            assert(pre_fr.push((cur_blk, cur_root)) =~= seq![(cur_blk, cur_root)]);
        }
    }
    proof { lemma_frontier_room(pre, *len, cur_blk); }
    if *len >= 64 {
        return Err(Error::InvalidGeometry);
    }
    let idx_slot = *len;
    peaks[idx_slot] = cur_blk;
    roots[idx_slot] = cur_root;
    *len = idx_slot + 1;
    proof {
        assert forall|i: int| 0 <= i < idx_slot implies peaks[i] == pre[i] by {};
        lemma_frontier_push(pre, *peaks, idx_slot, cur_blk);
        assert(spec_wframes(*peaks, *roots, *len as nat) =~= pre_fr.push((cur_blk, cur_root)));
    }
    Ok(())
}

/// Fold frontier blocks `peaks[0..len]` followed by the implicit unwritten tail `[n, 2^height)`
/// (blinded by `pad`) into the single sequence Merkle root `R_n`. On a frontier for `[0, n)` with
/// a matching pad this never fails.
#[verifier::spinoff_prover]
fn compute_tree_root(
    peaks: &[Block; 64],
    roots: &[NodeHash; 64],
    len: usize,
    n: u64,
    height: u8,
    unwritten: u64,
    pad: Option<Seed>,
) -> (out: Option<NodeHash>)
    requires
        frontier_ok(*peaks, len, n),
        height < 64,
        (n as nat) + (unwritten as nat) == pow2(height as nat),
        pad is Some <==> unwritten > 0,
    ensures
        out is Some,
        out matches Some(r) ==> spec_feed_blocks(
            Seq::empty(),
            spec_proj(spec_wframes(*peaks, *roots, len as nat))
                + spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        ) == seq![(height, r)],
{
    proof {
        pow2_u64_shift(height);
        pow2_64_eq();
        pow2_mono(height as nat, 63);
        assert(pow2(64) == 2 * pow2(63));
    }
    let mut stack = MerkleStack::new();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            frontier_ok(*peaks, len, n),
            (n as nat) <= pow2(63),
            stack.valid(),
            strict_height_stack(stack.view()),
            stack_span(stack.view()) == if i == 0 { 0 } else { block_end_excl(peaks[i - 1]) },
            stack.view() == spec_feed_blocks(Seq::empty(), spec_proj(spec_wframes(*peaks, *roots, i as nat))),
        decreases len - i,
    {
        proof {
            assert(frontier_block_ok(peaks[i as int], i as int));
            if i > 0 {
                assert(frontier_link_ok(peaks[i - 1], peaks[i as int]));
            }
            lemma_push_aligned(stack.view(), peaks[i as int].height, roots[i as int]);
        }
        if stack.push_and_merge(peaks[i].height, roots[i]).is_err() {
            return None;
        }
        proof {
            let fr = spec_wframes(*peaks, *roots, i as nat);
            let x = (peaks[i as int], roots[i as int]);
            assert(spec_wframes(*peaks, *roots, (i + 1) as nat) =~= fr.push(x));
            lemma_proj_push(fr, x);
            lemma_feed_push(Seq::empty(), spec_proj(fr), (x.0.height, x.1));
        }
        i += 1;
    }
    if fold_unwritten_tail(n, unwritten, pad, &mut stack).is_err() {
        return None;
    }
    proof {
        lemma_stack_single(stack.view(), height as nat);
        spec_feed_blocks_append(
            Seq::empty(),
            spec_proj(spec_wframes(*peaks, *roots, len as nat)),
            spec_unwritten_blocks(pad, spec_cover(n as nat, unwritten as nat)),
        );
    }
    stack.finish(height)
}

impl FrontierWriter {
    /// Invariant established by [`FrontierWriter::new`] and preserved because the fields are private: the
    /// frontier is `peaks(n)`.
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& self.frontier.n <= MAX_LEAVES
        &&& frontier_ok(self.frontier.peaks, self.frontier.len, self.frontier.n)
        &&& frontier_blocks(self.frontier.peaks, self.frontier.len, self.frontier.n as nat)
        &&& frontier_hist_ok(self.frontier)
    }

    /// Create a fresh empty writer sequence (`len() == 0`) bound to `domain` and `author` from an
    /// ephemeral [`RootSeed`].
    pub fn new(domain: Domain, author: PublicKey, root_seed: RootSeed) -> (out: Self)
        ensures
            out.len_spec() == 0,
            out.history_spec() == Seq::<Digest>::empty(),
            out.tracks_history(),
            out.domain_spec() == domain,
            out.author_spec() == author,
    {
        let seed_val = root_seed.as_seed();
        let seq_id = hash_seq(&seed_val.0);
        proof {
            reveal(frontier_blocks);
            reveal(frontier_hist_ok);
            assert(spec_peaks(0) =~= Seq::<Block>::empty());
        }
        Self {
            domain,
            author,
            root_seed,
            seq_id,
            frontier: Frontier {
                n: 0,
                peaks: [Block { height: 0, start: 0 }; 64],
                roots: [NodeHash([0u8; 32]); 64],
                len: 0,
                #[cfg(verus_keep_ghost)]
                history: Ghost(Seq::empty()),
                #[cfg(verus_keep_ghost)]
                gseq: Ghost(seq_id),
                #[cfg(verus_keep_ghost)]
                gkr: Ghost(Seed(root_seed.bytes_spec())),
                #[cfg(verus_keep_ghost)]
                ok: Ghost(true),
            },
            latest_sig: Signature([0u8; 64]),
        }
    }

    pub closed spec fn len_spec(&self) -> u64 {
        self.frontier.n
    }

    pub closed spec fn domain_spec(&self) -> Domain {
        self.domain
    }

    pub closed spec fn author_spec(&self) -> PublicKey {
        self.author
    }

    pub closed spec fn seq_id_spec(&self) -> SequenceId {
        self.seq_id
    }

    /// The writer's secret [`RootSeed`] as a [`Seed`] (verification only: it names the seeds the
    /// writer derives, as in `spec_root_seeds`, and never leaves the writer at run time).
    pub closed spec fn root_seed_spec(&self) -> Seed {
        Seed(self.root_seed.bytes_spec())
    }

    /// Signature of the latest completed step (meaningful when `len_spec() > 0`).
    pub closed spec fn signature_spec(&self) -> Signature {
        self.latest_sig
    }

    /// Whether the writer tracks its history: its frontier roots are the node hashes of the tree
    /// over [`FrontierWriter::history_spec`] under its own sequence ID and root seed. True for a new
    /// writer and kept by every step prepared on the writer itself.
    pub closed spec fn tracks_history(&self) -> bool {
        &&& self.frontier.ok@
        &&& self.frontier.gseq@ == self.seq_id
        &&& self.frontier.gkr@ == Seed(self.root_seed.bytes_spec())
    }

    /// The digests of the leaves `[0, len())` written so far, adopted and own, in order.
    pub closed spec fn history_spec(&self) -> Seq<Digest> {
        self.frontier.history@
    }

    /// The specification root of the full tree over [`FrontierWriter::history_spec`] (§5, leaves salted
    /// from the root seed, padding from the root seed).
    pub closed spec fn tree_root_spec(&self) -> NodeHash {
        spec_hist_root(self.seq_id, Seed(self.root_seed.bytes_spec()), self.frontier.history@)
    }

    /// The latest signature is a valid signature by the author over the signing message of
    /// [`FrontierWriter::tree_root_spec`] at the minimal height for `len()`.
    pub closed spec fn latest_signed_spec(&self) -> bool {
        &&& valid_public_key(self.author.0)
        &&& valid_signature(
            self.author.0,
            spec_hash_sign(self.domain, self.tree_root_spec(), self.seq_id, spec_tree_height(self.frontier.n as nat) as u8)@,
            self.latest_sig.0,
        )
    }

    /// A writer that tracks its history has one digest per leaf in it.
    pub proof fn lemma_history_len(tracked &self)
        ensures self.tracks_history() ==> self.history_spec().len() == self.len_spec() as nat,
    {
        use_type_invariant(self);
        reveal(frontier_hist_ok);
    }

    /// A writer that tracks its history stores, as its frontier roots, the node hashes of the
    /// blocks of `peaks(len())` over the full tree of its history salted from its root seed.
    pub proof fn lemma_roots_hist(tracked &self)
        ensures
            self.tracks_history() ==> self.roots_spec()
                == spec_hist_roots(self.seq_id_spec(), self.root_seed_spec(), self.history_spec()),
    {
        use_type_invariant(self);
        reveal(frontier_hist_ok);
        reveal(frontier_blocks);
        if self.tracks_history() {
            let hr = spec_hist_roots(self.seq_id, Seed(self.root_seed.bytes_spec()), self.frontier.history@);
            if self.frontier.n == 0 {
                assert(spec_peaks(0) =~= Seq::<Block>::empty());
            }
            assert(self.roots_spec() =~= hr);
        }
    }

    /// The prefix seeds are the seeds derived from the root seed for the blocks of `peaks(len())`.
    pub proof fn lemma_prefix_seeds(&self)
        ensures
            self.prefix_seeds_spec() == spec_root_seeds(self.seq_id_spec(), self.root_seed_spec(), self.len_spec() as nat),
    {
        assert(self.prefix_seeds_spec() =~= spec_root_seeds(self.seq_id_spec(), self.root_seed_spec(),
            self.len_spec() as nat));
    }

    /// The stored frontier roots, one per block of `peaks(len())`, tallest first.
    pub closed spec fn roots_spec(&self) -> Seq<NodeHash> {
        Seq::new(self.frontier.len as nat, |i: int| self.frontier.roots[i])
    }

    /// Prefix seeds of `peaks(n) = cover(0, n)`, tallest block first, derived from the root seed.
    pub closed spec fn prefix_seeds_spec(&self) -> Seq<Seed> {
        spec_peaks(self.frontier.n as nat).map_values(
            |blk: Block|
                spec_derive_subseed(
                    self.seq_id,
                    64,
                    0,
                    Seed(self.root_seed.bytes_spec()),
                    blk.height as nat,
                    blk.start as nat,
                ),
        )
    }

    /// Padding pad of the tree signed at `n` (`Some` iff `n` is not a power of two), derived from
    /// the root seed.
    pub closed spec fn pad_spec(&self) -> Option<Seed> {
        if (self.frontier.n as nat) < pow2(spec_tree_height(self.frontier.n as nat)) {
            Some(spec_hash_pad(self.root_seed.bytes_spec(), self.frontier.n))
        } else {
            None
        }
    }

    /// Application [`Domain`] bound to every root signature in this sequence.
    pub fn domain(&self) -> (out: Domain)
        ensures out == self.domain_spec(),
    {
        self.domain
    }

    /// Author's Ed25519 [`PublicKey`] verified on each completed step.
    pub fn author(&self) -> (out: PublicKey)
        ensures out == self.author_spec(),
    {
        self.author
    }

    /// Public 16-octet [`SequenceId`] derived from this writer's secret [`RootSeed`].
    pub fn seq_id(&self) -> (out: SequenceId)
        ensures out == self.seq_id_spec(),
    {
        self.seq_id
    }

    /// Total number of leaves (adopted + own) committed to this sequence so far.
    pub fn len(&self) -> (out: u64)
        ensures out == self.len_spec(),
    {
        self.frontier.n
    }

    /// Return `true` iff zero leaves have been committed to this sequence.
    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.len_spec() == 0),
    {
        self.frontier.n == 0
    }

    /// Build the full-tree proof ([`SeedMode::Prefix`], no hashes) over all `self.len()` leaves
    /// of this session, signed by the signature of the latest completed step.
    ///
    /// `entries` is the full ordered list of leaf entries `[0, self.len())`: the digests (or table
    /// keys `R`) of every leaf of the sequence, own and adopted. The writer does not store them,
    /// so the caller supplies them.
    ///
    /// The prefix seeds for `peaks(self.len())` and the pad are derived from the writer's
    /// [`RootSeed`], as for each step. The result is the proof a
    /// [`FrontierTracker`](crate::FrontierTracker) that admitted every step of this session
    /// returns from [`FrontierTracker::full_proof`](crate::FrontierTracker::full_proof), built the
    /// same way through [`PeakProof::full_tree`].
    ///
    /// Like `full_tree`, it checks only the shape of the inputs, not that `entries` are the
    /// leaves that were signed. Run the result through [`verify_proof`](crate::verify_proof)
    /// before discarding the proofs it replaces. [`Writer::full_proof`](crate::Writer::full_proof)
    /// keeps the entries itself and needs no such check.
    ///
    /// # Errors
    ///
    /// - [`Error::EmptySequence`] if no step has been completed (`self.len() == 0`).
    /// - [`Error::InvalidEntries`] if `entries.len() != self.len()`.
    ///
    /// Verus proves that, for a writer that tracks its history (one that has completed only steps
    /// it prepared itself) and whose latest signature is valid (which a successful
    /// [`FrontierWriter::complete_step`] establishes), the specification accepts the result with the
    /// root of the tree over all digests written so far, when `entries` resolve to those digests
    /// in order.
    pub fn full_proof<R>(&self, entries: Vec<R>) -> (out: Result<PeakProof<R>, Error>)
        ensures
            (out == Err::<PeakProof<R>, Error>(Error::EmptySequence)) <==> self.len_spec() == 0,
            (out == Err::<PeakProof<R>, Error>(Error::InvalidEntries)) <==> (self.len_spec() > 0
                && entries@.len() != self.len_spec() as nat),
            match out {
                Ok(p) => {
                    &&& self.len_spec() > 0
                    &&& spec_is_full_tree(&p, self.len_spec())
                    &&& p.author == self.author_spec()
                    &&& p.seq_id == self.seq_id_spec()
                    &&& p.seeds@ == self.prefix_seeds_spec()
                    &&& spec_prefix_seeds_from(&p, self.root_seed_spec())
                    &&& p.pad == self.pad_spec()
                    &&& p.entries@ == entries@
                    &&& p.signature == self.signature_spec()
                    &&& (self.tracks_history() && self.latest_signed_spec() ==> spec_verify_proof(
                        self.domain_spec(), abstract_peak_proof(&p, self.history_spec()),
                    ) == Some(self.tree_root_spec()))
                }
                Err(e) => e == Error::EmptySequence || e == Error::InvalidEntries,
            },
    {
        proof { use_type_invariant(self); }
        let n = self.frontier.n;
        if n == 0 {
            return Err(Error::EmptySequence);
        }
        proof {
            pow2_u64_shift(63);
            pow2_64_eq();
            spec_peaks_len_bound(n);
        }
        let k_root = self.root_seed.as_seed();
        let blocks = peaks(n);
        let mut seeds: Vec<Seed> = Vec::with_capacity(blocks.len());
        let mut i: usize = 0;
        while i < blocks.len()
            invariant
                1 <= n <= MAX_LEAVES,
                n == self.frontier.n,
                k_root.0 == self.root_seed.bytes_spec(),
                blocks.valid(),
                blocks.view() == spec_peaks(n as nat),
                valid_tiling(0, n as nat, blocks.view()),
                i <= blocks.view().len(),
                seeds@ =~= self.prefix_seeds_spec().take(i as int),
            decreases blocks.view().len() - i,
        {
            let blk = blocks.get(i);
            proof {
                crate::verify::verus_proofs::valid_tiling_bounds(0, n as nat, blocks.view(), i as int);
            }
            seeds.push(derive_subseed(&self.seq_id, 64, 0, k_root, blk.height, blk.start));
            proof {
                assert(seeds@ =~= self.prefix_seeds_spec().take((i + 1) as int));
            }
            i += 1;
        }
        proof {
            assert(seeds@ =~= self.prefix_seeds_spec());
        }
        let height = tree_height(n);
        proof { pow2_u64_shift(height); }
        let unwritten = (1u64 << height) - n;
        let pad = if unwritten > 0 { Some(hash_pad(&k_root.0, n)) } else { None };
        let out = PeakProof::full_tree(self.author, self.seq_id, n, seeds, pad, entries, self.latest_sig);
        proof {
            if out is Ok && self.tracks_history() && self.latest_signed_spec() {
                lemma_full_output(*self, out->Ok_0);
            }
            assert(self.prefix_seeds_spec() =~= spec_root_seeds(self.seq_id, self.root_seed_spec(), n as nat));
        }
        out
    }

    /// The root seed as a [`Seed`].
    closed spec fn step_kr(&self) -> Seed {
        Seed(self.root_seed.bytes_spec())
    }

    /// The leaf count after a step adopting `adopted`.
    closed spec fn step_m(&self, adopted: Seq<Digest>) -> nat {
        self.frontier.n as nat + adopted.len() + 1
    }

    /// The tree height of a step adopting `adopted`.
    closed spec fn step_height(&self, adopted: Seq<Digest>) -> u8 {
        spec_tree_height(self.step_m(adopted)) as u8
    }

    /// The unwritten leaf count of a step adopting `adopted`.
    closed spec fn step_unwritten(&self, adopted: Seq<Digest>) -> u64 {
        (pow2(spec_tree_height(self.step_m(adopted))) - self.step_m(adopted)) as u64
    }

    /// The pad of a step adopting `adopted`.
    closed spec fn step_pad(&self, adopted: Seq<Digest>) -> Option<Seed> {
        if self.step_unwritten(adopted) > 0 {
            Some(spec_hash_pad(self.step_kr().0, self.step_m(adopted) as u64))
        } else {
            None
        }
    }

    /// The seeds of the frontier `peaks(m)` after a step adopting `adopted`.
    closed spec fn step_seeds(&self, adopted: Seq<Digest>) -> Seq<Seed> {
        spec_root_seeds(self.seq_id, self.step_kr(), self.step_m(adopted))
    }

    /// The extension fold of a step adopting `adopted` then `own`: the stored frontier, the leaves
    /// of the new digests with root-derived salts, and the padding.
    closed spec fn step_fold(&self, adopted: Seq<Digest>, own: Digest) -> Seq<(Block, NodeHash)> {
        spec_ext_fold(
            self.seq_id, self.roots_spec(), self.frontier.n as nat, self.step_m(adopted),
            self.step_seeds(adopted), adopted.push(own), self.step_pad(adopted), self.step_unwritten(adopted),
        )
    }

    /// The hypotheses of the extension lemmas hold for a step adopting `adopted` then `own`.
    closed spec fn step_ready(&self, adopted: Seq<Digest>, own: Digest) -> bool {
        spec_ext_ready(
            self.roots_spec(), self.frontier.n as nat, self.step_m(adopted), adopted.push(own),
            self.step_pad(adopted), self.step_height(adopted), self.step_unwritten(adopted),
            spec_ext_split(self.frontier.n as nat, self.step_m(adopted)),
        )
    }

    proof fn lemma_step_ready(tracked &self, adopted: Seq<Digest>, own: Digest)
        requires
            self.step_m(adopted) <= MAX_LEAVES,
        ensures
            frontier_hist_ok(self.frontier),
            self.step_ready(adopted, own),
            self.step_height(adopted) < 64,
            spec_tree_height(self.step_m(adopted)) < 64,
            pow2(self.step_height(adopted) as nat) <= pow2(63),
            self.step_m(adopted) + self.step_unwritten(adopted) == pow2(self.step_height(adopted) as nat),
            self.frontier.len as nat == spec_peaks(self.frontier.n as nat).len(),
            spec_wframes(self.frontier.peaks, self.frontier.roots, self.frontier.len as nat)
                == spec_hidden_frames(spec_peaks(self.frontier.n as nat), self.roots_spec()),
    {
        use_type_invariant(self);
        let n = self.frontier.n;
        let mm = self.step_m(adopted);
        pow2_u64_shift(63);
        pow2_64_eq();
        lemma_ext_split(n, mm as u64);
        spec_tree_height_props(mm);
        spec_tree_height_le_63(mm as u64);
        pow2_mono(spec_tree_height(mm), 63);
        lemma_frontier_peaks(self.frontier.peaks, self.frontier.len, n);
        assert(spec_wframes(self.frontier.peaks, self.frontier.roots, self.frontier.len as nat)
            =~= spec_hidden_frames(spec_peaks(n as nat), self.roots_spec()));
    }

    /// The frontier a step prepares keeps the history invariant.
    proof fn lemma_next_hist(self, adopted: Seq<Digest>, own: Digest, next: Frontier)
        requires
            frontier_hist_ok(self.frontier),
            self.step_m(adopted) <= MAX_LEAVES,
            self.step_ready(adopted, own),
            next.n as nat == self.step_m(adopted),
            frontier_nodes(next.peaks, next.roots, next.len, self.step_fold(adopted, own), self.step_m(adopted)),
            next.history@ == self.frontier.history@ + adopted.push(own),
            next.gseq@ == self.seq_id,
            next.gkr@ == self.step_kr(),
            next.ok@ == self.tracks_history(),
        ensures
            frontier_hist_ok(next),
    {
        reveal(frontier_hist_ok);
        if next.ok@ {
            reveal(frontier_nodes);
            reveal(frontier_blocks);
            let n = self.frontier.n as nat;
            let m = self.step_m(adopted);
            let kr = self.step_kr();
            let ds = adopted.push(own);
            let hist = self.frontier.history@;
            let roots = self.roots_spec();
            let split = spec_ext_split(n, m);
            let ps = spec_peaks(m);
            let g = self.step_fold(adopted, own);
            pow2_64_eq();
            pow2_u64_shift(63);
            spec_tree_height_le_63(m as u64);
            assert(self.step_unwritten(adopted) == spec_hist_unwritten(m) as u64);
            assert(self.step_pad(adopted) == spec_hist_pad(kr, m));
            assert(self.step_height(adopted) == spec_tree_height(m) as u8);
            assert(n > 0 ==> forall|j: int| 0 <= j < spec_peaks(n).len()
                ==> roots[j] == spec_node_hash(spec_hist_fold(self.seq_id, kr, hist), #[trigger] spec_peaks(n)[j]));
            lemma_step_history(self.seq_id, kr, hist, roots, n, m, ds, split);
            let fr = spec_wframes(next.peaks, next.roots, next.len as nat);
            assert forall|j: int| 0 <= j < next.len implies next.roots[j]
                == spec_node_hash(spec_hist_fold(next.gseq@, next.gkr@, next.history@), #[trigger] spec_peaks(next.n as nat)[j]) by {
                assert(spec_proj(fr)[j] == (fr[j].0.height, fr[j].1));
                assert(fr[j] == (next.peaks[j], next.roots[j]));
            }
        }
    }

    /// The adopted-leaf loop of [`FrontierWriter::prepare_step`]: hash each adopted digest with its
    /// root-derived salt and push it onto the frontier copy. Returns the adopted digests.
    #[verifier::spinoff_prover]
    fn push_adopted_leaves(
        &self,
        adopted: &[Digest],
        _own: Digest,
        k_root: Seed,
        next_peaks: &mut [Block; 64],
        next_roots: &mut [NodeHash; 64],
        next_len: &mut usize,
    ) -> (out: Vec<Digest>)
        requires
            self.step_m(adopted@) <= MAX_LEAVES,
            self.step_ready(adopted@, _own),
            k_root == self.step_kr(),
            frontier_ok(*old(next_peaks), *old(next_len), self.frontier.n),
            wstack(self.step_fold(adopted@, _own), pow2(self.step_height(adopted@) as nat),
                *old(next_peaks), *old(next_roots), *old(next_len), self.frontier.n as nat),
        ensures
            frontier_ok(*final(next_peaks), *final(next_len), (self.frontier.n + adopted@.len()) as u64),
            wstack(self.step_fold(adopted@, _own), pow2(self.step_height(adopted@) as nat),
                *final(next_peaks), *final(next_roots), *final(next_len), self.frontier.n as nat + adopted@.len()),
            out@ == adopted@,
    {
        let n = self.frontier.n;
        let ghost kr = self.step_kr();
        let ghost n0 = n as nat;
        let ghost mm = self.step_m(adopted@);
        let ghost ds = adopted@.push(_own);
        let ghost roots = self.roots_spec();
        let ghost h_s = self.step_height(adopted@);
        let ghost u_s = self.step_unwritten(adopted@);
        let ghost pad_s = self.step_pad(adopted@);
        let ghost split = spec_ext_split(n0, mm);
        let ghost g = self.step_fold(adopted@, _own);
        let ghost total = pow2(h_s as nat);
        let mut cur_idx = n;
        let mut i: usize = 0;
        let mut adopted_copy: Vec<Digest> = Vec::with_capacity(adopted.len());
        while i < adopted.len()
            invariant
                i <= adopted.len(),
                frontier_ok(*next_peaks, *next_len, cur_idx),
                cur_idx as nat == n as nat + i as nat,
                (n as nat) + (adopted.len() as nat) < MAX_LEAVES as nat,
                adopted_copy@ == adopted@.take(i as int),
                k_root == kr,
                n0 == n as nat,
                mm == n0 + adopted@.len() + 1,
                ds == adopted@.push(_own),
                total == pow2(h_s as nat),
                spec_ext_ready(roots, n0, mm, ds, pad_s, h_s, u_s, split),
                g == spec_ext_fold(self.seq_id, roots, n0, mm, spec_root_seeds(self.seq_id, kr, mm), ds, pad_s, u_s),
                wstack(g, total, *next_peaks, *next_roots, *next_len, cur_idx as nat),
            decreases adopted.len() - i,
        {
            let d = adopted[i];
            adopted_copy.push(d);
            let salt = derive_subseed(&self.seq_id, 64, 0, k_root, 0, cur_idx);
            let lh = hash_leaf(&d, &salt, &self.seq_id);
            let ghost (p0, r0, len0) = (*next_peaks, *next_roots, *next_len);
            if writer_push_leaf(next_peaks, next_roots, next_len, cur_idx, lh).is_err() {
                proof { assert(false); } // unreachable: the frontier is `peaks(cur_idx)`
                return adopted_copy;
            }
            proof {
                assert(ds[cur_idx - n0] == d);
                lemma_wstack_push(self.seq_id, kr, roots, n0, mm, ds, pad_s, h_s, u_s, split,
                    p0, r0, len0, *next_peaks, *next_roots, *next_len, cur_idx as nat, lh);
                assert(adopted@.take(i + 1) =~= adopted@.take(i as int).push(d));
            }
            cur_idx += 1;
            i += 1;
        }
        proof { assert(adopted@.take(adopted.len() as int) =~= adopted@); }
        adopted_copy
    }

    /// The writer's count is at most `MAX_LEAVES` (from its type invariant).
    proof fn lemma_len_bound(tracked &self)
        ensures self.frontier.n <= MAX_LEAVES,
    {
        use_type_invariant(self);
    }

    /// Steps of [`FrontierWriter::prepare_step`] that fold the new leaves: push the `adopted` leaves onto
    /// the frontier copy ([`Self::push_adopted_leaves`]), snapshot the left-sibling hashes of
    /// leaf `k`, then push the own leaf. Returns the adopted digests and the left-sibling hashes.
    #[verifier::spinoff_prover]
    fn fold_step_leaves(
        &self,
        adopted: &[Digest],
        own: Digest,
        k_root: Seed,
        next_peaks: &mut [Block; 64],
        next_roots: &mut [NodeHash; 64],
        next_len: &mut usize,
    ) -> (out: (Vec<Digest>, Vec<NodeHash>))
        requires
            self.step_m(adopted@) <= MAX_LEAVES,
            self.step_ready(adopted@, own),
            k_root == self.step_kr(),
            *old(next_peaks) == self.frontier.peaks,
            *old(next_roots) == self.frontier.roots,
            *old(next_len) == self.frontier.len,
            pow2(self.step_height(adopted@) as nat) <= pow2(63),
            spec_wframes(self.frontier.peaks, self.frontier.roots, self.frontier.len as nat)
                == spec_hidden_frames(spec_peaks(self.frontier.n as nat), self.roots_spec()),
        ensures
            ({
                let mm = self.step_m(adopted@);
                let g = self.step_fold(adopted@, own);
                let total = pow2(self.step_height(adopted@) as nat);
                let pk = spec_peaks((mm - 1) as nat);
                &&& frontier_ok(*final(next_peaks), *final(next_len), mm as u64)
                &&& frontier_nodes(*final(next_peaks), *final(next_roots), *final(next_len), g, mm)
                &&& out.0@ == adopted@
                &&& out.1@.len() == pk.len()
                &&& forall|j: int| 0 <= j < pk.len() ==> spec_is_node(g, total, (pk[j], #[trigger] out.1@[j]))
            }),
    {
        proof { use_type_invariant(self); }
        let n = self.frontier.n;
        let k = n + adopted.len() as u64;
        let ghost kr = self.step_kr();
        let ghost n0 = n as nat;
        let ghost mm = self.step_m(adopted@);
        let ghost ds = adopted@.push(own);
        let ghost roots = self.roots_spec();
        let ghost h_s = self.step_height(adopted@);
        let ghost u_s = self.step_unwritten(adopted@);
        let ghost pad_s = self.step_pad(adopted@);
        let ghost split = spec_ext_split(n0, mm);
        let ghost g = self.step_fold(adopted@, own);
        let ghost total = pow2(h_s as nat);
        proof {
            lemma_wstack_initial(self.seq_id, roots, n0, mm, self.step_seeds(adopted@), ds, pad_s, h_s, u_s, split,
                *next_peaks, *next_roots, *next_len);
        }
        let adopted_copy = self.push_adopted_leaves(adopted, own, k_root, next_peaks, next_roots, next_len);

        // Snapshot the `cover(0, k)` left-sibling hashes immediately before pushing leaf `k`.
        let mut own_left_hashes: Vec<NodeHash> = Vec::with_capacity(*next_len);
        let mut lh_i: usize = 0;
        while lh_i < *next_len
            invariant
                lh_i <= *next_len,
                *next_len <= 64,
                own_left_hashes@ == Seq::new(lh_i as nat, |j: int| next_roots[j]),
            decreases *next_len - lh_i,
        {
            own_left_hashes.push(next_roots[lh_i]);
            proof {
                assert(Seq::new((lh_i + 1) as nat, |j: int| next_roots[j])
                    =~= Seq::new(lh_i as nat, |j: int| next_roots[j]).push(next_roots[lh_i as int]));
            }
            lh_i += 1;
        }
        proof {
            // The left-sibling hashes are the roots of `peaks(k)`, nodes of `g`.
            lemma_frontier_nodes(*next_peaks, *next_roots, *next_len, g, total, k);
            lemma_frontier_peaks(*next_peaks, *next_len, k);
            assert forall|j: int| 0 <= j < spec_peaks(k as nat).len() implies spec_is_node(
                g, total, (spec_peaks(k as nat)[j], #[trigger] own_left_hashes@[j])) by {
                assert(own_left_hashes@[j] == next_roots[j]);
            }
        }

        let own_salt = derive_subseed(&self.seq_id, 64, 0, k_root, 0, k);
        let own_lh = hash_leaf(&own, &own_salt, &self.seq_id);
        let ghost (p0, r0, len0) = (*next_peaks, *next_roots, *next_len);
        if writer_push_leaf(next_peaks, next_roots, next_len, k, own_lh).is_err() {
            proof { assert(false); } // unreachable: the frontier is `peaks(k)`
            return (adopted_copy, own_left_hashes);
        }
        proof {
            assert(ds[k - n0] == own);
            lemma_wstack_push(self.seq_id, kr, roots, n0, mm, ds, pad_s, h_s, u_s, split,
                p0, r0, len0, *next_peaks, *next_roots, *next_len, k as nat, own_lh);
            lemma_frontier_nodes(*next_peaks, *next_roots, *next_len, g, total, (k + 1) as u64);
        }
        (adopted_copy, own_left_hashes)
    }

    /// The step of [`FrontierWriter::prepare_step`] that derives, from the root seed, the seeds of the
    /// blocks of the new frontier `peaks(next_n)` that end after `n`, in order.
    #[verifier::spinoff_prover]
    fn step_new_seeds(
        &self,
        k_root: Seed,
        n: u64,
        next_peaks: &[Block; 64],
        next_len: usize,
        _next_n: u64,
    ) -> (out: Vec<Seed>)
        requires
            n < _next_n,
            _next_n <= MAX_LEAVES,
            k_root == self.step_kr(),
            frontier_blocks(*next_peaks, next_len, _next_n as nat),
        ensures
            out@ == spec_root_seeds(self.seq_id, self.step_kr(), _next_n as nat).subrange(
                spec_ext_split(n as nat, _next_n as nat), spec_peaks(_next_n as nat).len() as int),
            out@.len() > 0,
    {
        let ghost ps = spec_peaks(_next_n as nat);
        let ghost fs = spec_root_seeds(self.seq_id, self.step_kr(), _next_n as nat);
        let ghost split = spec_ext_split(n as nat, _next_n as nat);
        proof {
            reveal(frontier_blocks);
            pow2_64_eq();
            lemma_ext_split(n, _next_n);
            spec_peaks_len_bound(_next_n);
            crate::block::spec_cover_valid_tiling(0, _next_n);
            crate::block::verus_proofs::valid_tiling_sorted(0, _next_n as nat, ps);
        }
        let mut new_seeds: Vec<Seed> = Vec::new();
        let mut p_idx: usize = 0;
        while p_idx < next_len
            invariant
                p_idx <= next_len,
                next_len <= 64,
                next_len as nat == ps.len(),
                forall|j: int| 0 <= j < next_len ==> next_peaks[j] == #[trigger] ps[j],
                forall|j: int| 0 <= j < ps.len() ==> block_valid(#[trigger] ps[j]),
                peaks_extension(spec_peaks(n as nat), ps, n as nat, split),
                k_root == self.step_kr(),
                ps == spec_peaks(_next_n as nat),
                fs == spec_root_seeds(self.seq_id, self.step_kr(), _next_n as nat),
                new_seeds@ == fs.subrange(split, if p_idx < split { split } else { p_idx as int }),
            decreases next_len - p_idx,
        {
            let blk = next_peaks[p_idx];
            proof { assert(blk == ps[p_idx as int]); }
            if blk.end_excl() > n {
                let s = derive_subseed(&self.seq_id, 64, 0, k_root, blk.height, blk.start);
                proof {
                    assert(s == fs[p_idx as int]);
                    assert(fs.subrange(split, p_idx + 1) =~= fs.subrange(split, p_idx as int).push(s));
                }
                new_seeds.push(s);
            }
            p_idx += 1;
        }
        new_seeds
    }

    /// Phase 1 (keyless): compute the candidate frontier, tree root, and single 32-octet signing
    /// message for appending `adopted` followed by `own` without mutating `self`.
    ///
    /// # Errors
    ///
    /// - [`Error::SequenceFull`] if `self.len() + adopted.len() + 1 > MAX_LEAVES` (`2^63`), in
    ///   which case the caller should rotate to a fresh [`FrontierWriter`] with a new random
    ///   [`RootSeed`].
    ///
    /// No other error is possible.
    ///
    /// Verus proves that [`PreparedStep::message`] is the specification's signing message
    /// (`spec_hash_sign`) for the step's root, the writer's domain and sequence ID, and the minimal
    /// height, and that the root is the root §5 computes for the stored frontier followed by the
    /// leaves of `adopted` and `own` (salted from the root seed) and the padding (see
    /// `VERIFICATION.md`).
    #[verifier::spinoff_prover]
    pub fn prepare_step(
        &self,
        adopted: &[Digest],
        own: Digest,
    ) -> (out: Result<PreparedStep, Error>)
        ensures
            match out {
                Ok(ps) => {
                    &&& ps.expected_len_spec() == self.len_spec()
                    &&& ps.next_len_spec() as nat == self.len_spec() as nat + adopted@.len() + 1
                    &&& ps.prepared_by(*self)
                    &&& ps.same_origin(*self)
                    &&& ps.seq_id_spec() == self.seq_id_spec()
                    &&& ps.domain_spec() == self.domain_spec()
                    &&& ps.adopted_spec() == adopted@
                    &&& ps.own_spec() == own
                    &&& ps.height_spec() as nat == spec_tree_height(ps.next_len_spec() as nat)
                    &&& ps.message_spec() == spec_hash_sign(
                        self.domain_spec(), ps.root_spec(), self.seq_id_spec(), ps.height_spec())
                },
                Err(e) => e == Error::SequenceFull,
            },
            (out is Err && out->Err_0 == Error::SequenceFull)
                <==> (self.len_spec() as nat + adopted@.len() + 1 > MAX_LEAVES as nat),
    {
        proof {
            self.lemma_len_bound();
            pow2_u64_shift(63);
            pow2_64_eq();
        }
        let n = self.frontier.n;
        let m = adopted.len() as u64;
        if m >= MAX_LEAVES - n {
            return Err(Error::SequenceFull);
        }
        let k = n + m;
        let next_n = k + 1;
        proof { self.lemma_step_ready(adopted@, own); }

        let mut next_peaks = self.frontier.peaks;
        let mut next_roots = self.frontier.roots;
        let mut next_len = self.frontier.len;
        let k_root = self.root_seed.as_seed();

        // Push the adopted leaves, snapshot the left-sibling hashes of leaf `k`, push the own leaf.
        let (adopted_copy, own_left_hashes) =
            self.fold_step_leaves(adopted, own, k_root, &mut next_peaks, &mut next_roots, &mut next_len);

        let height = tree_height(next_n);
        proof { pow2_u64_shift(height); }
        let tree_cap: u64 = 1u64 << height;
        let unwritten = tree_cap - next_n;
        // Per-signature pad, derived from the root seed (never from the GGM tree).
        let pad = if unwritten > 0 { Some(hash_pad(&k_root.0, next_n)) } else { None };
        let ghost ps = spec_peaks(next_n as nat);
        let ghost g = self.step_fold(adopted@, own);
        proof {
            assert(height == self.step_height(adopted@));
            assert(unwritten == self.step_unwritten(adopted@));
            assert(pad == self.step_pad(adopted@));
        }

        let root = match compute_tree_root(
            &next_peaks,
            &next_roots,
            next_len,
            next_n,
            height,
            unwritten,
            pad,
        ) {
            Some(r) => r,
            None => {
                proof { assert(false); } // unreachable: `peaks(next_n)` and the pad fold to one root
                return Err(Error::InvalidGeometry);
            }
        };
        let message = hash_sign(&self.domain, &root, &self.seq_id, height);
        proof {
            // The new frontier is `peaks(next_n)` with the node hashes of `g`.
            reveal(frontier_nodes);
        }

        // Derive seeds for newly completed frontier blocks (`end_excl > n`).
        // The last such block is always `step_block(next_n)` (`own_seed`).
        let mut new_seeds = self.step_new_seeds(k_root, n, &next_peaks, next_len, next_n);
        let ghost seeds_all = new_seeds@;
        let own_seed = match new_seeds.pop() {
            Some(s) => s,
            None => {
                proof { assert(false); } // unreachable: the last block ends at `next_n > n`
                return Err(Error::InvalidGeometry);
            }
        };
        let ghost fs = self.step_seeds(adopted@);
        let ghost split = spec_ext_split(n as nat, next_n as nat);
        proof {
            lemma_ext_split(n, next_n);
            assert(own_seed == fs[ps.len() - 1]);
            assert(new_seeds@ =~= fs.subrange(split, ps.len() - 1));
        }

        let next = Frontier {
            n: next_n,
            peaks: next_peaks,
            roots: next_roots,
            len: next_len,
            #[cfg(verus_keep_ghost)]
            history: Ghost(self.frontier.history@ + adopted@.push(own)),
            #[cfg(verus_keep_ghost)]
            gseq: Ghost(self.seq_id),
            #[cfg(verus_keep_ghost)]
            gkr: Ghost(self.step_kr()),
            #[cfg(verus_keep_ghost)]
            ok: Ghost(self.tracks_history()),
        };
        proof { self.lemma_next_hist(adopted@, own, next); }
        proof {
            assert(adopted_copy@.push(own) == adopted@.push(own));
            assert(prepared_parts(
                *self, n, next, height, unwritten, pad, root, message, own, adopted_copy@,
                own_left_hashes@, own_seed, new_seeds@,
            )) by {
                reveal(prepared_parts);
            }
        }
        let out = PreparedStep {
            expected_n: n,
            next,
            height,
            unwritten,
            pad,
            root,
            message,
            own_digest: own,
            adopted: adopted_copy,
            own_left_hashes,
            own_seed,
            extra_seeds: new_seeds,
            seq_id: self.seq_id,
            domain: self.domain,
            #[cfg(verus_keep_ghost)]
            origin: Ghost(*self),
        };
        Ok(out)
    }

    /// Phase 2: strictly verify `signature` over [`PreparedStep::message`] against `self.author()`,
    /// advance `self`, and emit the canonical loose [`PeakProof`] with the step's adopted digests
    /// and extra seeds.
    ///
    /// If verification fails, `self` was already advanced since `prepared` was created, or
    /// `prepared` was created by another writer, `self` is left unchanged.
    ///
    /// # Errors
    ///
    /// In each case `self` is left unchanged.
    ///
    /// - [`Error::StalePreparedStep`] if `self.len()` no longer matches the length when `prepared`
    ///   was built (another step was completed in between), or `prepared` was built by a writer
    ///   with another sequence ID or domain.
    /// - [`Error::InvalidPublicKey`] if `self.author()` does not decode as an Ed25519 point.
    /// - [`Error::InvalidSignature`] if `signature` fails strict Ed25519 verification over
    ///   `prepared.message()`.
    ///
    /// # Guarantees
    ///
    /// When `prepared` was returned by [`FrontierWriter::prepare_step`] on this writer in its current
    /// state, Verus proves that on `Ok` the specification (§5) accepts the emitted loose proof with
    /// `own_root`, and accepts with the same root a proof that reveals `adopted` and then the own
    /// digest at their leaf positions under the frontier roots stored before the step, with salts
    /// derived from the root seed; the writer's history grows by those digests, and a writer that
    /// tracked its history keeps doing so, with `own_root` as its tree root and `signature` valid
    /// for it. `complete_step` checks that `prepared` was built by a writer with this writer's
    /// length, sequence ID and domain. The sequence ID is a hash of the root seed and a root seed is
    /// never reused across writers, so this identifies the writer; the theorem is stated for a
    /// prepared step whose origin has this writer's root seed and frontier.
    ///
    /// On `Ok` the emitted proof is in loose form for this writer's author and sequence ID, with
    /// span the new `len()`, which is the old one plus the adopted digests and the own digest.
    /// Conversely, `complete_step` returns `Ok` whenever the prepared step has this writer's
    /// length, sequence ID and domain, the author key decodes, and `signature` is valid for
    /// [`PreparedStep::message`].
    #[verifier::spinoff_prover]
    #[allow(clippy::vec_init_then_push)]
    pub fn complete_step(
        &mut self,
        prepared: PreparedStep,
        signature: Signature,
    ) -> (out: Result<StepOutput, Error>)
        ensures
            out is Err ==> *final(self) == *old(self),
            out is Ok ==> final(self).len_spec() == prepared.next_len_spec(),
            out is Ok ==> final(self).signature_spec() == signature,
            final(self).root_seed_spec() == old(self).root_seed_spec(),
            final(self).seq_id_spec() == old(self).seq_id_spec(),
            out matches Ok(o) ==> o.adopted@ == prepared.adopted_spec()
                && o.own_proof.entries@ == seq![prepared.own_spec()],
            out matches Ok(o) ==> {
                &&& o.own_proof.author == old(self).author_spec()
                &&& o.own_proof.seq_id == old(self).seq_id_spec()
                &&& spec_is_loose_form(&o.own_proof)
                &&& spec_leaf_span(o.own_proof.height, o.own_proof.unwritten) == final(self).len_spec() as nat
                &&& final(self).len_spec() as nat == old(self).len_spec() as nat + o.adopted@.len() + 1
            },
            final(self).domain_spec() == old(self).domain_spec(),
            final(self).author_spec() == old(self).author_spec(),
            (old(self).len_spec() == prepared.expected_len_spec()
                && old(self).seq_id_spec() == prepared.seq_id_spec()
                && old(self).domain_spec() == prepared.domain_spec()
                && valid_public_key(old(self).author_spec().0)
                && valid_signature(old(self).author_spec().0, prepared.message_spec()@, signature.0)) ==> out is Ok,
            (out is Err && out->Err_0 == Error::StalePreparedStep) <==> (
                old(self).len_spec() != prepared.expected_len_spec()
                || old(self).seq_id_spec() != prepared.seq_id_spec()
                || old(self).domain_spec() != prepared.domain_spec()),
            (prepared.prepared_by(*old(self)) || prepared.same_origin(*old(self))) ==> match out {
                Ok(o) => {
                    &&& o.own_root == prepared.root_spec()
                    &&& o.adopted@ == prepared.adopted_spec()
                    &&& spec_step_accepted(
                        old(self).domain_spec(),
                        o,
                        old(self).len_spec() as nat,
                        old(self).roots_spec(),
                        prepared.own_spec(),
                        final(self).prefix_seeds_spec(),
                        final(self).len_spec() as nat,
                    )
                    &&& final(self).history_spec() == old(self).history_spec() + o.adopted@.push(prepared.own_spec())
                    &&& o.extra_seeds@.push(o.own_proof.seeds@[0]) == spec_root_seeds(old(self).seq_id_spec(),
                        old(self).root_seed_spec(), final(self).len_spec() as nat)
                        .skip(spec_ext_split(old(self).len_spec() as nat, final(self).len_spec() as nat))
                    &&& (old(self).tracks_history() ==> {
                        &&& final(self).tracks_history()
                        &&& final(self).tree_root_spec() == o.own_root
                        &&& final(self).latest_signed_spec()
                    })
                },
                Err(_) => true,
            },
    {
        proof {
            use_type_invariant(&prepared);
            lemma_writer_hist_ok(&*self);
        }
        if self.frontier.n != prepared.expected_n
            || !bytes_eq(&self.seq_id.0, &prepared.seq_id.0)
            || !bytes_eq(&self.domain.0, &prepared.domain.0)
        {
            return Err(Error::StalePreparedStep);
        }
        proof {
            assert(self.seq_id.0 =~= prepared.seq_id.0);
            assert(self.domain.0 =~= prepared.domain.0);
        }
        let key = match EdKey::from_bytes(&self.author.0) {
            Some(k) => k,
            None => return Err(Error::InvalidPublicKey),
        };
        if !key.verify_strict(&prepared.message, &signature.0) {
            return Err(Error::InvalidSignature);
        }

        // The signature is valid: commit the writer state.
        self.frontier = prepared.next;
        self.latest_sig = signature;

        let (first_hidden, run_lengths) = if prepared.next.n == 1 {
            let mut rl = Vec::with_capacity(1);
            rl.push(1u64);
            (false, rl)
        } else {
            let mut rl = Vec::with_capacity(2);
            rl.push(prepared.next.n - 1);
            rl.push(1u64);
            (true, rl)
        };
        let mut seeds = Vec::with_capacity(1);
        seeds.push(prepared.own_seed);
        let mut entries = Vec::with_capacity(1);
        entries.push(prepared.own_digest);
        let own_proof = PeakProof {
            author: self.author,
            seq_id: self.seq_id,
            height: prepared.height,
            unwritten: prepared.unwritten,
            pad: prepared.pad,
            first_hidden,
            run_lengths,
            seed_mode: SeedMode::LooseStep,
            seeds,
            hashes: prepared.own_left_hashes,
            entries,
            signature,
        };
        let ghost ps = prepared;
        proof { lemma_step_shape(ps); }
        let out = StepOutput {
            own_proof,
            own_root: prepared.root,
            adopted: prepared.adopted,
            extra_seeds: prepared.extra_seeds,
        };
        proof {
            if ps.prepared_by(*old(self)) || ps.same_origin(*old(self)) {
                let w = *old(self);
                if !ps.prepared_by(w) {
                    lemma_prepared_by_transfer(ps, w);
                }
                assert(out.own_proof.run_lengths@ == spec_ext_runs((ps.next.n - 1) as nat, ps.next.n as nat));
                assert(out.own_proof.seeds@ == seq![ps.own_seed]);
                assert(out.own_proof.entries@ == seq![ps.own_digest]);
                assert(valid_public_key(w.author.0));
                assert(valid_signature(w.author.0, ps.message@, out.own_proof.signature.0));
                lemma_step_output(w, ps, out, *self);
                lemma_step_hist_output(w, ps, out, *self, signature);
            }
        }
        Ok(out)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Debug for FrontierWriter {
    /// Prints the sequence's identity and length only; never the root seed, frontier or leaves.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("FrontierWriter")
            .field("domain", &self.domain())
            .field("author", &self.author())
            .field("seq_id", &self.seq_id())
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

#[cfg(not(verus_keep_ghost))]
impl FrontierWriter {
    /// Run [`FrontierWriter::prepare_step`], call `sign` once on the 32-octet root message, and commit
    /// the step with [`FrontierWriter::complete_step`].
    ///
    /// `sign` must return a signature. Callers whose signer can fail, is asynchronous, or lives in
    /// hardware should call [`FrontierWriter::prepare_step`] and [`FrontierWriter::complete_step`] themselves, which
    /// exist for that: sign [`PreparedStep::message`] however is needed, then complete the step (or
    /// drop the prepared step, which leaves the writer unchanged).
    ///
    /// # Errors
    ///
    /// - [`Error::SequenceFull`] if appending `adopted.len() + 1` leaves would exceed
    ///   [`MAX_LEAVES`].
    /// - [`Error::InvalidPublicKey`] if `self.author()` does not decode as an Ed25519 point.
    /// - [`Error::InvalidSignature`] if the signature returned by `sign` fails strict Ed25519
    ///   verification.
    ///
    /// `step` never returns [`Error::StalePreparedStep`], because it prepares and completes the
    /// step under one `&mut self` borrow. On any error `self` is left unchanged.
    ///
    /// `step` is outside the Verus proofs (it takes a closure), but it only composes
    /// [`FrontierWriter::prepare_step`] and [`FrontierWriter::complete_step`] on the same writer, so the
    /// guarantees of `complete_step` apply to its result.
    pub fn step<F: FnOnce(&[u8; 32]) -> Signature>(
        &mut self,
        adopted: &[Digest],
        own: Digest,
        sign: F,
    ) -> Result<StepOutput, Error> {
        let prepared = self.prepare_step(adopted, own)?;
        let sig = sign(prepared.message());
        self.complete_step(prepared, sig)
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};

    /// A writer whose count is set directly to `n`, since reaching `MAX_LEAVES` by appending is
    /// infeasible. The frontier has the right `peaks(n)` blocks but placeholder roots, which
    /// only affect the computed root; this test does not check it.
    fn writer_at(sk: &SigningKey, n: u64) -> FrontierWriter {
        let author = PublicKey(sk.verifying_key().to_bytes());
        let domain = Domain::from_context(b"sequence-full");
        let mut w = FrontierWriter::new(domain, author, RootSeed::from_bytes([3u8; 16]));
        let mut start = 0u64;
        for h in (0..64u8).rev() {
            if n & (1u64 << h) != 0 {
                let f = &mut w.frontier;
                f.peaks[f.len] = Block { height: h, start };
                f.roots[f.len] = NodeHash([h; 32]);
                f.len += 1;
                start += 1u64 << h;
            }
        }
        w.frontier.n = n;
        w
    }

    #[test]
    fn prepare_step_reports_sequence_full_at_max_leaves() {
        let sk = SigningKey::from_bytes(&[9u8; 32]);
        let d = Digest([0x5A; 32]);
        let sign = |msg: &[u8; 32]| Signature(sk.sign(msg).to_bytes());

        let mut w = writer_at(&sk, MAX_LEAVES - 1);
        // One leaf short of capacity: adopting one more would overflow, so `step` and
        // `prepare_step` both refuse and leave the writer unchanged.
        assert_eq!(w.prepare_step(&[d], d).unwrap_err(), Error::SequenceFull);
        assert_eq!(w.step(&[d], d, sign).unwrap_err(), Error::SequenceFull);
        assert_eq!(w.len(), MAX_LEAVES - 1);

        // The final leaf still fits.
        let out = w.step(&[], d, sign).unwrap();
        assert_eq!(w.len(), MAX_LEAVES);
        assert_eq!(out.own_proof.height, 63);
        assert_eq!(out.own_proof.unwritten, 0);

        // Full: nothing more can be appended.
        assert_eq!(w.prepare_step(&[], d).unwrap_err(), Error::SequenceFull);
        assert_eq!(w.step(&[], d, sign).unwrap_err(), Error::SequenceFull);
        assert_eq!(w.len(), MAX_LEAVES);
    }
}
