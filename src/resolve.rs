//! Resolving a proof's entries to the digests they stand for.
use crate::types::Digest;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Resolves a proof's entry references to 32-octet digests.
pub trait DigestResolver<R> {
    spec fn spec_resolve(&self, r: R) -> Digest;

    fn resolve(&self, r: &R) -> (out: Digest)
        ensures out == self.spec_resolve(*r);
}

/// Identity resolver for proofs whose entries are digests.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct IdentityResolver;

impl DigestResolver<Digest> for IdentityResolver {
    open spec fn spec_resolve(&self, r: Digest) -> Digest {
        r
    }

    fn resolve(&self, r: &Digest) -> (out: Digest) {
        *r
    }
}

pub const ZERO_32: [u8; 32] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// Indexed slice resolver for proofs whose entries are `u32` indices (used by Stockfoil headers).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SliceResolver<'a> {
    pub digests: &'a [Digest],
}

impl<'a> SliceResolver<'a> {
    pub fn new(digests: &'a [Digest]) -> (out: Self)
        ensures out.digests@ == digests@,
    {
        Self { digests }
    }
}

impl<'a> DigestResolver<u32> for SliceResolver<'a> {
    open spec fn spec_resolve(&self, r: u32) -> Digest {
        if (r as int) < self.digests@.len() {
            self.digests@[r as int]
        } else {
            Digest(ZERO_32)
        }
    }

    fn resolve(&self, r: &u32) -> (out: Digest) {
        let idx = *r as usize;
        if idx < self.digests.len() {
            self.digests[idx]
        } else {
            Digest(ZERO_32)
        }
    }
}

pub open spec fn resolved_digests<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Seq<Digest> {
    Seq::new(entries.len(), |i: int| resolver.spec_resolve(entries[i]))
}

} // verus!
