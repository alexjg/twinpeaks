//! Domain-separated keyed-BLAKE3 hash primitives (specification §2.2) and application [`Domain`]
//! keys.
//!
//! Crate-private except for [`Domain`], which is re-exported at the crate root.
//!
//! Every hash in Twin Peaks uses BLAKE3 in 32-octet keyed mode (`blake3::keyed_hash`). Seven fixed
//! internal keys separate Merkle leaves, internal Merkle nodes, unwritten padding blocks, the
//! per-signature padding pad, sequence IDs, and left/right GGM tree branches; an eighth key
//! (`Domain`) binds root signing messages to an application-specific context string so signatures
//! from one protocol can never verify under another.
//!
//! | Constant / Type | Key derivation | Message layout | Input size |
//! | --- | --- | --- | ---: |
//! | `K_LEAF` | `derive_key("twinpeaks-v1 leaf", b"")` | `digest(32) \|\| salt(16) \|\| seq_id(16)` | 64 B |
//! | `K_NODE` | `derive_key("twinpeaks-v1 node", b"")` | `left(32) \|\| right(32)` | 64 B |
//! | `K_UNWRITTEN` | `derive_key("twinpeaks-v1 unwritten", b"")` | `pad(16) \|\| BE1(h) \|\| BE8(p)` | 25 B |
//! | `K_PAD` | `derive_key("twinpeaks-v1 pad", b"")` | `k_root(16) \|\| BE8(n)` | 24 B |
//! | `K_SEQ` | `derive_key("twinpeaks-v1 seq", b"")` | `k_root(16)` | 16 B |
//! | `K_GGM_L` | `derive_key("twinpeaks-v1 ggm-left", b"")` | `seed(16) \|\| seq_id(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 41 B |
//! | `K_GGM_R` | `derive_key("twinpeaks-v1 ggm-right", b"")` | `seed(16) \|\| seq_id(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 41 B |
//! | `Domain` | `derive_key("twinpeaks-v1 root", context)` | `root(32) \|\| seq_id(16) \|\| BE1(height)` | 49 B |
//!
//! Every message is at most 64 octets, so each primitive call executes a single BLAKE3 block
//! compression. Seeds, leaf salts, pads, and sequence IDs truncate the 32-octet digest to its
//! first 16 octets (`[0..16]`).
use crate::trusted::blake3_boundary;
#[cfg(verus_keep_ghost)]
use crate::trusted::blake3_boundary::keyed_digest;
use crate::types::{Digest, NodeHash, Seed, SequenceId};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Fixed 32-octet BLAKE3 key for blinded Merkle leaves: `blake3::derive_key("twinpeaks-v1 leaf", b"")`.
pub const K_LEAF: [u8; 32] = [
    67, 231, 48, 52, 95, 191, 51, 211, 128, 225, 126, 46, 213, 220, 177, 95, 24, 227, 87, 220,
    82, 96, 228, 131, 176, 195, 115, 241, 196, 104, 45, 82,
];

/// Fixed 32-octet BLAKE3 key for internal Merkle nodes: `blake3::derive_key("twinpeaks-v1 node", b"")`.
pub const K_NODE: [u8; 32] = [
    54, 180, 1, 18, 179, 59, 54, 32, 55, 195, 14, 86, 117, 42, 218, 107, 80, 40, 238, 84, 89, 235,
    90, 188, 113, 155, 145, 136, 129, 19, 184, 68,
];

/// Fixed 32-octet BLAKE3 key for blinded unwritten padding blocks: `blake3::derive_key("twinpeaks-v1 unwritten", b"")`.
pub const K_UNWRITTEN: [u8; 32] = [
    192, 95, 46, 40, 149, 5, 225, 6, 253, 19, 41, 18, 168, 141, 215, 106, 207, 169, 175, 92, 138,
    238, 47, 179, 175, 135, 50, 229, 177, 27, 186, 210,
];

/// Fixed 32-octet BLAKE3 key for the per-signature padding pad: `blake3::derive_key("twinpeaks-v1 pad", b"")`.
pub const K_PAD: [u8; 32] = [
    6, 240, 32, 14, 252, 183, 125, 53, 35, 218, 119, 195, 236, 224, 152, 113, 252, 197, 101, 245,
    19, 39, 38, 167, 12, 99, 38, 152, 222, 132, 137, 66,
];

/// Fixed 32-octet BLAKE3 key for public [`SequenceId`] derivation: `blake3::derive_key("twinpeaks-v1 seq", b"")`.
pub const K_SEQ: [u8; 32] = [
    166, 138, 76, 29, 209, 134, 142, 2, 212, 222, 199, 121, 58, 113, 25, 138, 98, 171, 185, 19,
    56, 64, 126, 191, 101, 144, 7, 40, 99, 174, 134, 121,
];

/// Fixed 32-octet BLAKE3 key for left-child GGM derivation: `blake3::derive_key("twinpeaks-v1 ggm-left", b"")`.
pub const K_GGM_L: [u8; 32] = [
    9, 178, 174, 33, 67, 31, 183, 33, 196, 193, 199, 0, 200, 223, 21, 80, 229, 105, 50, 170, 29,
    145, 196, 47, 64, 136, 124, 158, 5, 21, 159, 135,
];

/// Fixed 32-octet BLAKE3 key for right-child GGM derivation: `blake3::derive_key("twinpeaks-v1 ggm-right", b"")`.
pub const K_GGM_R: [u8; 32] = [
    56, 66, 165, 26, 56, 114, 147, 106, 130, 84, 91, 187, 214, 99, 201, 12, 177, 35, 127, 50, 171,
    73, 50, 212, 93, 159, 173, 171, 147, 201, 206, 43,
];

/// Default 32-octet root-signing BLAKE3 key: `blake3::derive_key("twinpeaks-v1 root", b"")`.
pub const K_SIGN_DEFAULT: [u8; 32] = [
    86, 189, 75, 222, 218, 137, 15, 35, 65, 239, 196, 116, 53, 141, 165, 231, 141, 118, 78, 72, 97,
    162, 135, 77, 174, 48, 120, 183, 87, 29, 17, 130,
];

/// Application domain-separator key binding Ed25519 root signatures to a specific protocol.
///
/// Wraps the 32-octet BLAKE3 key `blake3::derive_key("twinpeaks-v1 root", context)`. Every tree
/// root is signed as the 32-octet message `BLAKE3_KEYED(domain, root || seq_id || BE1(height))`
/// (specification §2.2), so proofs signed under one `Domain` fail verification with
/// [`Error::InvalidSignature`](crate::Error::InvalidSignature) under any other `Domain`.
///
/// Applications that may share Ed25519 keys with other protocols should derive a dedicated domain
/// via [`Domain::from_context`] rather than using [`Domain::DEFAULT`].
///
/// # Examples
///
/// ```
/// use twinpeaks::Domain;
///
/// // Applications sharing Ed25519 keys across protocols should bind a distinct context:
/// let app_domain = Domain::from_context(b"my-commit-graph-v1");
/// assert_ne!(app_domain, Domain::DEFAULT);
/// assert_eq!(Domain::DEFAULT, Domain::from_context(b""));
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Domain(pub [u8; 32]);

impl Domain {
    /// Default Twin Peaks domain derived from the empty context:
    /// `blake3::derive_key("twinpeaks-v1 root", b"")`.
    pub const DEFAULT: Self = Self(K_SIGN_DEFAULT);

    /// Construct a `Domain` directly from a precomputed 32-octet `derive_key("twinpeaks-v1 root", context)` output.
    ///
    /// Useful for defining `const` application domains without recomputing `derive_key` at runtime.
    pub const fn from_raw_key(key: [u8; 32]) -> (out: Self)
        ensures out.0 == key,
    {
        Self(key)
    }
}

/// Big-endian 8-octet encoding of a `u64` (§1 `BE8`).
pub open spec fn spec_be8(x: u64) -> Seq<u8> {
    seq![
        ((x >> 56u64) & 0xffu64) as u8,
        ((x >> 48u64) & 0xffu64) as u8,
        ((x >> 40u64) & 0xffu64) as u8,
        ((x >> 32u64) & 0xffu64) as u8,
        ((x >> 24u64) & 0xffu64) as u8,
        ((x >> 16u64) & 0xffu64) as u8,
        ((x >> 8u64) & 0xffu64) as u8,
        (x & 0xffu64) as u8,
    ]
}

pub open spec fn spec_first16(x: [u8; 32]) -> [u8; 16] {
    [
        x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7],
        x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15],
    ]
}

pub open spec fn spec_hash_leaf(digest: Digest, salt: Seed, seq_id: SequenceId) -> NodeHash {
    NodeHash(keyed_digest(K_LEAF, digest.0@ + salt.0@ + seq_id.0@))
}

pub open spec fn spec_hash_node(left: NodeHash, right: NodeHash) -> NodeHash {
    NodeHash(keyed_digest(K_NODE, left.0@ + right.0@))
}

/// Blinded hash `U(pad, h, p)` of the unwritten padding block `(h, p)` (§3.3).
pub open spec fn spec_hash_unwritten(pad: Seed, h: u8, p: u64) -> NodeHash {
    NodeHash(keyed_digest(K_UNWRITTEN, pad.0@ + seq![h] + spec_be8(p)))
}

/// Per-signature padding pad `pad_n = BLAKE3_KEYED(K_PAD, k_root || BE8(n))[0..16]` (§3.3).
pub open spec fn spec_hash_pad(k_root: [u8; 16], n: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_PAD, k_root@ + spec_be8(n))))
}

pub open spec fn spec_hash_sign(
    domain: Domain,
    root: NodeHash,
    seq_id: SequenceId,
    height: u8,
) -> [u8; 32] {
    keyed_digest(domain.0, root.0@ + seq_id.0@ + seq![height])
}

pub open spec fn spec_hash_seq(k_root: [u8; 16]) -> SequenceId {
    SequenceId(spec_first16(keyed_digest(K_SEQ, k_root@)))
}

/// GGM message `seed(16) || seq_id(16) || BE1(child_h) || BE8(child_p)` (§2.2, §3.2).
pub open spec fn spec_ggm_msg(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seq<u8> {
    seed.0@ + seq_id.0@ + seq![child_h] + spec_be8(child_p)
}

pub open spec fn spec_ggm_left(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_L, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}

pub open spec fn spec_ggm_right(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_R, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}

fn first16(bytes: &[u8; 32]) -> (out: [u8; 16])
    ensures out == spec_first16(*bytes),
{
    let out: [u8; 16] = [
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ];
    out
}

fn be8_bytes(x: u64) -> (out: [u8; 8])
    ensures out@ == spec_be8(x),
{
    let out: [u8; 8] = [
        ((x >> 56u64) & 0xffu64) as u8,
        ((x >> 48u64) & 0xffu64) as u8,
        ((x >> 40u64) & 0xffu64) as u8,
        ((x >> 32u64) & 0xffu64) as u8,
        ((x >> 24u64) & 0xffu64) as u8,
        ((x >> 16u64) & 0xffu64) as u8,
        ((x >> 8u64) & 0xffu64) as u8,
        (x & 0xffu64) as u8,
    ];
    assert(out@ =~= spec_be8(x));
    out
}

/// Hash a written leaf [`Digest`] blinded by its 16-octet leaf `salt`, bound to the sequence
/// `seq_id`: `BLAKE3_KEYED(K_LEAF, digest || salt || seq_id)`.
pub fn hash_leaf(digest: &Digest, salt: &Seed, seq_id: &SequenceId) -> (out: NodeHash)
    ensures out == spec_hash_leaf(*digest, *salt, *seq_id),
{
    let mut buf: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> buf[j] == digest.0[j],
        decreases 32 - i,
    {
        buf[i] = digest.0[i];
        i += 1;
    }
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16,
            forall|j: int| 0 <= j < 32 ==> buf[j] == digest.0[j],
            forall|j: int| 0 <= j < k ==> buf[32 + j] == salt.0[j],
        decreases 16 - k,
    {
        buf[32 + k] = salt.0[k];
        k += 1;
    }
    let mut m: usize = 0;
    while m < 16
        invariant
            m <= 16,
            forall|j: int| 0 <= j < 32 ==> buf[j] == digest.0[j],
            forall|j: int| 0 <= j < 16 ==> buf[32 + j] == salt.0[j],
            forall|j: int| 0 <= j < m ==> buf[48 + j] == seq_id.0[j],
        decreases 16 - m,
    {
        buf[48 + m] = seq_id.0[m];
        m += 1;
    }
    assert(buf@ =~= digest.0@ + salt.0@ + seq_id.0@);
    NodeHash(blake3_boundary::keyed_hash(&K_LEAF, &buf))
}

/// Hash two sibling Merkle nodes into their parent:
/// `BLAKE3_KEYED(K_NODE, left || right)`.
pub fn hash_node(left: &NodeHash, right: &NodeHash) -> (out: NodeHash)
    ensures out == spec_hash_node(*left, *right),
{
    let mut buf: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> buf[j] == left.0[j],
        decreases 32 - i,
    {
        buf[i] = left.0[i];
        i += 1;
    }
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            forall|j: int| 0 <= j < 32 ==> buf[j] == left.0[j],
            forall|j: int| 0 <= j < k ==> buf[32 + j] == right.0[j],
        decreases 32 - k,
    {
        buf[32 + k] = right.0[k];
        k += 1;
    }
    assert(buf@ =~= left.0@ + right.0@);
    NodeHash(blake3_boundary::keyed_hash(&K_NODE, &buf))
}

/// Compute the 32-octet root signing message signed by Ed25519:
/// `BLAKE3_KEYED(domain, root || seq_id || [height])`.
pub fn hash_sign(
    domain: &Domain,
    root: &NodeHash,
    seq_id: &SequenceId,
    height: u8,
) -> (out: [u8; 32])
    ensures out == spec_hash_sign(*domain, *root, *seq_id, height),
{
    let mut buf: [u8; 49] = [0u8; 49];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> buf[j] == root.0[j],
        decreases 32 - i,
    {
        buf[i] = root.0[i];
        i += 1;
    }
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16,
            forall|j: int| 0 <= j < 32 ==> buf[j] == root.0[j],
            forall|j: int| 0 <= j < k ==> buf[32 + j] == seq_id.0[j],
        decreases 16 - k,
    {
        buf[32 + k] = seq_id.0[k];
        k += 1;
    }
    buf[48] = height;
    assert(buf@ =~= root.0@ + seq_id.0@ + seq![height]);
    blake3_boundary::keyed_hash(&domain.0, &buf)
}

/// Derive the public 16-octet [`SequenceId`] from a secret 16-octet root seed:
/// `BLAKE3_KEYED(K_SEQ, k_root)[0..16]`.
pub fn hash_seq(k_root: &[u8; 16]) -> (out: SequenceId)
    ensures out == spec_hash_seq(*k_root),
{
    let digest = blake3_boundary::keyed_hash(&K_SEQ, k_root);
    SequenceId(first16(&digest))
}

/// Build the 25-octet padding-block message `pad(16) || BE1(h) || BE8(p)`.
fn seed_block_msg(seed: &Seed, h: u8, p: u64) -> (out: [u8; 25])
    ensures out@ == seed.0@ + seq![h] + spec_be8(p),
{
    let mut buf: [u8; 25] = [0u8; 25];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> buf[j] == seed.0[j],
        decreases 16 - i,
    {
        buf[i] = seed.0[i];
        i += 1;
    }
    buf[16] = h;
    let be = be8_bytes(p);
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            forall|j: int| 0 <= j < 16 ==> buf[j] == seed.0[j],
            buf[16] == h,
            forall|j: int| 0 <= j < m ==> buf[17 + j] == be[j],
        decreases 8 - m,
    {
        buf[17 + m] = be[m];
        m += 1;
    }
    assert(buf@ =~= seed.0@ + seq![h] + spec_be8(p));
    buf
}

/// Build the 41-octet GGM message `seed(16) || seq_id(16) || BE1(child_h) || BE8(child_p)`.
fn ggm_msg(seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> (out: [u8; 41])
    ensures out@ == spec_ggm_msg(*seed, *seq_id, child_h, child_p),
{
    let mut buf: [u8; 41] = [0u8; 41];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> buf[j] == seed.0[j],
        decreases 16 - i,
    {
        buf[i] = seed.0[i];
        i += 1;
    }
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16,
            forall|j: int| 0 <= j < 16 ==> buf[j] == seed.0[j],
            forall|j: int| 0 <= j < k ==> buf[16 + j] == seq_id.0[j],
        decreases 16 - k,
    {
        buf[16 + k] = seq_id.0[k];
        k += 1;
    }
    buf[32] = child_h;
    let be = be8_bytes(child_p);
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            forall|j: int| 0 <= j < 16 ==> buf[j] == seed.0[j],
            forall|j: int| 0 <= j < 16 ==> buf[16 + j] == seq_id.0[j],
            buf[32] == child_h,
            forall|j: int| 0 <= j < m ==> buf[33 + j] == be[j],
        decreases 8 - m,
    {
        buf[33 + m] = be[m];
        m += 1;
    }
    assert(buf@ =~= spec_ggm_msg(*seed, *seq_id, child_h, child_p));
    buf
}

fn ggm_step(key: &[u8; 32], seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == Seed(spec_first16(keyed_digest(*key, spec_ggm_msg(*seed, *seq_id, child_h, child_p)))),
{
    let buf = ggm_msg(seed, seq_id, child_h, child_p);
    let digest = blake3_boundary::keyed_hash(key, &buf);
    Seed(first16(&digest))
}

/// Derive the per-signature padding pad for a tree with `n` written leaves:
/// `pad_n = BLAKE3_KEYED(K_PAD, k_root || BE8(n))[0..16]`.
///
/// The pad is derived from the writer's root seed directly (never from the GGM tree), so no
/// disclosed GGM seed reveals it. It blinds the padding blocks of the tree signed at `n`.
pub fn hash_pad(k_root: &[u8; 16], n: u64) -> (out: Seed)
    ensures out == spec_hash_pad(*k_root, n),
{
    let mut buf: [u8; 24] = [0u8; 24];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> buf[j] == k_root[j],
        decreases 16 - i,
    {
        buf[i] = k_root[i];
        i += 1;
    }
    let be = be8_bytes(n);
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            forall|j: int| 0 <= j < 16 ==> buf[j] == k_root[j],
            forall|j: int| 0 <= j < m ==> buf[16 + j] == be[j],
        decreases 8 - m,
    {
        buf[16 + m] = be[m];
        m += 1;
    }
    assert(buf@ =~= k_root@ + spec_be8(n));
    let digest = blake3_boundary::keyed_hash(&K_PAD, &buf);
    Seed(first16(&digest))
}

/// Hash the unwritten padding block `(h, p)` of a tree blinded by `pad`:
/// `U(pad, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad || BE1(h) || BE8(p))`.
///
/// Padding blocks are defined only for the blocks of `cover(n, 2^height - n)`; they are not
/// recursively consistent (`U(pad, h, p)` is not the node hash of its two children).
pub fn hash_unwritten(pad: &Seed, h: u8, p: u64) -> (out: NodeHash)
    ensures out == spec_hash_unwritten(*pad, h, p),
{
    let buf = seed_block_msg(pad, h, p);
    NodeHash(blake3_boundary::keyed_hash(&K_UNWRITTEN, &buf))
}

/// Derive the left child GGM seed at `(child_h, child_p)` from parent `seed` in the sequence
/// `seq_id`: `BLAKE3_KEYED(K_GGM_L, seed || seq_id || [child_h] || child_p.to_be_bytes())[0..16]`.
pub fn ggm_left(seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == spec_ggm_left(*seed, *seq_id, child_h, child_p),
{
    ggm_step(&K_GGM_L, seed, seq_id, child_h, child_p)
}

/// Derive the right child GGM seed at `(child_h, child_p)` from parent `seed` in the sequence
/// `seq_id`: `BLAKE3_KEYED(K_GGM_R, seed || seq_id || [child_h] || child_p.to_be_bytes())[0..16]`.
pub fn ggm_right(seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == spec_ggm_right(*seed, *seq_id, child_h, child_p),
{
    ggm_step(&K_GGM_R, seed, seq_id, child_h, child_p)
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Domain {
    /// Derive an application-specific [`Domain`] from an arbitrary context byte string via
    /// `blake3::derive_key("twinpeaks-v1 root", context)`.
    ///
    /// Passing `b""` produces [`Domain::DEFAULT`]. Any non-empty protocol identifier (such as
    /// `b"stockfoil-v1"`) isolates signatures from all other protocols using the same Ed25519 key.
    pub fn from_context(context: &[u8]) -> Self {
        Self(blake3::derive_key("twinpeaks-v1 root", context))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precomputed_domain_keys_match_blake3_derive_key() {
        assert_eq!(K_LEAF, blake3::derive_key("twinpeaks-v1 leaf", b""));
        assert_eq!(K_NODE, blake3::derive_key("twinpeaks-v1 node", b""));
        assert_eq!(
            K_UNWRITTEN,
            blake3::derive_key("twinpeaks-v1 unwritten", b"")
        );
        assert_eq!(K_PAD, blake3::derive_key("twinpeaks-v1 pad", b""));
        assert_eq!(K_SEQ, blake3::derive_key("twinpeaks-v1 seq", b""));
        assert_eq!(K_GGM_L, blake3::derive_key("twinpeaks-v1 ggm-left", b""));
        assert_eq!(K_GGM_R, blake3::derive_key("twinpeaks-v1 ggm-right", b""));
        assert_eq!(K_SIGN_DEFAULT, blake3::derive_key("twinpeaks-v1 root", b""));
        assert_eq!(Domain::DEFAULT, Domain::from_context(b""));
        assert_ne!(Domain::DEFAULT, Domain::from_context(b"stockfoil-v1"));
    }

    #[test]
    fn pad_and_unwritten_hashes_match_message_layouts() {
        let k_root = [7u8; 16];
        let n = 600u64;
        let mut pad_msg = k_root.to_vec();
        pad_msg.extend_from_slice(&n.to_be_bytes());
        let pad = hash_pad(&k_root, n);
        assert_eq!(
            pad.0[..],
            blake3::keyed_hash(&K_PAD, &pad_msg).as_bytes()[..16]
        );
        assert_ne!(pad, hash_pad(&k_root, n + 1));

        let mut uw_msg = pad.0.to_vec();
        uw_msg.push(6);
        uw_msg.extend_from_slice(&640u64.to_be_bytes());
        assert_eq!(
            hash_unwritten(&pad, 6, 640).0,
            *blake3::keyed_hash(&K_UNWRITTEN, &uw_msg).as_bytes()
        );
    }

    #[test]
    fn be8_matches_u64_to_be_bytes() {
        for x in [0u64, 1, 255, 256, 0x0102_0304_0506_0708, u64::MAX] {
            assert_eq!(be8_bytes(x), x.to_be_bytes());
        }
    }
}
