//! Trusted volatile memory erasure boundary (1 contract: ZEROIZE-1).
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

// TRUST ZEROIZE-1: volatile zeroization of a 16-octet seed buffer.
#[verifier::external_body]
pub(crate) fn zeroize_seed(buf: &mut [u8; 16])
    ensures forall|i: int| 0 <= i < 16 ==> final(buf)[i] == 0u8,
{
    zeroize::Zeroize::zeroize(buf);
}

} // verus!
