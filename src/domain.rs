//! Domain-separated keyed BLAKE3 primitives (§2.2, §3.2–§3.4).
use crate::trusted::blake3_boundary;
#[cfg(verus_keep_ghost)]
use crate::trusted::blake3_boundary::keyed_digest;
use crate::types::{Digest, NodeHash, Seed};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// `blake3::derive_key("twinpeaks-v1 leaf", b"")`
pub const K_LEAF: [u8; 32] = [
    67, 231, 48, 52, 95, 191, 51, 211, 128, 225, 126, 46, 213, 220, 177, 95, 24, 227, 87, 220,
    82, 96, 228, 131, 176, 195, 115, 241, 196, 104, 45, 82,
];

/// `blake3::derive_key("twinpeaks-v1 node", b"")`
pub const K_NODE: [u8; 32] = [
    54, 180, 1, 18, 179, 59, 54, 32, 55, 195, 14, 86, 117, 42, 218, 107, 80, 40, 238, 84, 89, 235,
    90, 188, 113, 155, 145, 136, 129, 19, 184, 68,
];

/// `blake3::derive_key("twinpeaks-v1 ggm-left", b"")`
pub const K_GGM_L: [u8; 32] = [
    9, 178, 174, 33, 67, 31, 183, 33, 196, 193, 199, 0, 200, 223, 21, 80, 229, 105, 50, 170, 29,
    145, 196, 47, 64, 136, 124, 158, 5, 21, 159, 135,
];

/// `blake3::derive_key("twinpeaks-v1 ggm-right", b"")`
pub const K_GGM_R: [u8; 32] = [
    56, 66, 165, 26, 56, 114, 147, 106, 130, 84, 91, 187, 214, 99, 201, 12, 177, 35, 127, 50, 171,
    73, 50, 212, 93, 159, 173, 171, 147, 201, 206, 43,
];

/// `blake3::derive_key("twinpeaks-v1 bag", b"")`
pub const K_BAG: [u8; 32] = [
    238, 85, 229, 76, 175, 30, 200, 186, 18, 219, 43, 167, 20, 177, 21, 26, 27, 115, 26, 9, 246,
    56, 102, 127, 189, 255, 149, 11, 54, 216, 2, 182,
];

/// `blake3::derive_key("twinpeaks-v1 peak", b"")`
pub const K_SIGN_DEFAULT: [u8; 32] = [
    130, 53, 78, 234, 48, 27, 165, 213, 67, 152, 171, 43, 247, 237, 2, 101, 29, 190, 254, 131, 64,
    43, 114, 127, 195, 124, 73, 196, 230, 104, 74, 254,
];

/// Application domain separator key `K_SIGN(D) = derive_key("twinpeaks-v1 peak", app_domain)` (§2.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Domain(pub [u8; 32]);

impl Domain {
    /// Default Twin Peaks domain (`app_domain = b""`).
    pub const DEFAULT: Self = Self(K_SIGN_DEFAULT);

    /// Construct a `Domain` directly from a precomputed 32-octet `K_SIGN(D)` key.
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

pub open spec fn spec_hash_leaf(digest: Digest, salt: Seed) -> NodeHash {
    NodeHash(keyed_digest(K_LEAF, digest.0@ + salt.0@))
}

pub open spec fn spec_hash_node(left: NodeHash, right: NodeHash) -> NodeHash {
    NodeHash(keyed_digest(K_NODE, left.0@ + right.0@))
}

pub open spec fn spec_hash_bag(left: NodeHash, right: NodeHash) -> NodeHash {
    NodeHash(keyed_digest(K_BAG, left.0@ + right.0@))
}

pub open spec fn spec_hash_sign(domain: Domain, root: NodeHash, n: u64) -> [u8; 32] {
    keyed_digest(domain.0, root.0@ + spec_be8(n))
}

pub open spec fn spec_ggm_left(seed: Seed, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_L, seed.0@ + seq![child_h] + spec_be8(child_p))))
}

pub open spec fn spec_ggm_right(seed: Seed, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_R, seed.0@ + seq![child_h] + spec_be8(child_p))))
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

/// `H(0, i) = BLAKE3_KEYED(K_LEAF, digest || salt)` (§3.3).
pub fn hash_leaf(digest: &Digest, salt: &Seed) -> (out: NodeHash)
    ensures out == spec_hash_leaf(*digest, *salt),
{
    let mut buf: [u8; 48] = [0u8; 48];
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
    assert(buf@ =~= digest.0@ + salt.0@);
    NodeHash(blake3_boundary::keyed_hash(&K_LEAF, &buf))
}

/// `H(h, p) = BLAKE3_KEYED(K_NODE, left || right)` (§3.3).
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

/// Concatenate two 32-octet values.
fn concat32(a: &[u8; 32], b: &[u8; 32]) -> (out: [u8; 64])
    ensures out@ == a@ + b@,
{
    let mut buf: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> buf[j] == a[j],
        decreases 32 - i,
    {
        buf[i] = a[i];
        i += 1;
    }
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            forall|j: int| 0 <= j < 32 ==> buf[j] == a[j],
            forall|j: int| 0 <= j < k ==> buf[32 + j] == b[j],
        decreases 32 - k,
    {
        buf[32 + k] = b[k];
        k += 1;
    }
    assert(buf@ =~= a@ + b@);
    buf
}

/// Bag two peak roots oldest first: `BLAKE3_KEYED(K_BAG, left || right)`.
pub fn hash_bag(left: &NodeHash, right: &NodeHash) -> (out: NodeHash)
    ensures out == spec_hash_bag(*left, *right),
{
    let buf = concat32(&left.0, &right.0);
    NodeHash(blake3_boundary::keyed_hash(&K_BAG, &buf))
}

/// The signed message for a log of `n` leaves with bagged root `root`:
/// `BLAKE3_KEYED(K_SIGN(D), root || BE8(n))`.
pub fn hash_sign(domain: &Domain, root: &NodeHash, n: u64) -> (out: [u8; 32])
    ensures out == spec_hash_sign(*domain, *root, n),
{
    let mut buf: [u8; 40] = [0u8; 40];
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
    let be = be8_bytes(n);
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            forall|j: int| 0 <= j < 32 ==> buf[j] == root.0[j],
            forall|j: int| 0 <= j < m ==> buf[32 + j] == be[j],
        decreases 8 - m,
    {
        buf[32 + m] = be[m];
        m += 1;
    }
    assert(buf@ =~= root.0@ + spec_be8(n));
    blake3_boundary::keyed_hash(&domain.0, &buf)
}

fn ggm_step(key: &[u8; 32], seed: &Seed, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == Seed(spec_first16(keyed_digest(*key, seed.0@ + seq![child_h] + spec_be8(child_p)))),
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
    buf[16] = child_h;
    let be = be8_bytes(child_p);
    let mut m: usize = 0;
    while m < 8
        invariant
            m <= 8,
            forall|j: int| 0 <= j < 16 ==> buf[j] == seed.0[j],
            buf[16] == child_h,
            forall|j: int| 0 <= j < m ==> buf[17 + j] == be[j],
        decreases 8 - m,
    {
        buf[17 + m] = be[m];
        m += 1;
    }
    assert(buf@ =~= seed.0@ + seq![child_h] + spec_be8(child_p));
    let digest = blake3_boundary::keyed_hash(key, &buf);
    Seed(first16(&digest))
}

/// `seed(child_h, child_p) = BLAKE3_KEYED(K_GGM_L, seed || BE1(child_h) || BE8(child_p))[0..16]` (§3.2).
pub fn ggm_left(seed: &Seed, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == spec_ggm_left(*seed, child_h, child_p),
{
    ggm_step(&K_GGM_L, seed, child_h, child_p)
}

/// `seed(child_h, child_p) = BLAKE3_KEYED(K_GGM_R, seed || BE1(child_h) || BE8(child_p))[0..16]` (§3.2).
pub fn ggm_right(seed: &Seed, child_h: u8, child_p: u64) -> (out: Seed)
    ensures out == spec_ggm_right(*seed, child_h, child_p),
{
    ggm_step(&K_GGM_R, seed, child_h, child_p)
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl Domain {
    /// Derive a domain separator key for an application context string:
    /// `blake3::derive_key("twinpeaks-v1 peak", context)`.
    pub fn from_context(context: &[u8]) -> Self {
        Self(blake3::derive_key("twinpeaks-v1 peak", context))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precomputed_domain_keys_match_blake3_derive_key() {
        assert_eq!(K_LEAF, blake3::derive_key("twinpeaks-v1 leaf", b""));
        assert_eq!(K_NODE, blake3::derive_key("twinpeaks-v1 node", b""));
        assert_eq!(K_BAG, blake3::derive_key("twinpeaks-v1 bag", b""));
        assert_eq!(K_GGM_L, blake3::derive_key("twinpeaks-v1 ggm-left", b""));
        assert_eq!(K_GGM_R, blake3::derive_key("twinpeaks-v1 ggm-right", b""));
        assert_eq!(K_SIGN_DEFAULT, blake3::derive_key("twinpeaks-v1 peak", b""));
        assert_eq!(Domain::DEFAULT, Domain::from_context(b""));
        assert_ne!(Domain::DEFAULT, Domain::from_context(b"stockfoil-v1"));
    }

    #[test]
    fn be8_matches_u64_to_be_bytes() {
        for x in [0u64, 1, 255, 256, 0x0102_0304_0506_0708, u64::MAX] {
            assert_eq!(be8_bytes(x), x.to_be_bytes());
        }
    }
}
