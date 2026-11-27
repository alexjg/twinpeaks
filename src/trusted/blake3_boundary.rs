//! Trusted keyed BLAKE3 boundary (1 contract: BLAKE3-KEYED-1).
//! No collision resistance, injectivity, or PRF security is assumed here.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub uninterp spec fn keyed_digest(key: [u8; 32], msg: Seq<u8>) -> [u8; 32];

// TRUST BLAKE3-KEYED-1: deterministic 32-octet keyed BLAKE3 hash.
#[verifier::external_body]
pub(crate) fn keyed_hash(key: &[u8; 32], msg: &[u8]) -> (out: [u8; 32])
    ensures out == keyed_digest(*key, msg@),
{
    *blake3::keyed_hash(key, msg).as_bytes()
}

} // verus!
