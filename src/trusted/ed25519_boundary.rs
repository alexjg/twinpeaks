//! Trusted strict Ed25519 verification boundary (3 contracts: ED25519-TYPE-1,
//! ED25519-KEY-1, ED25519-VERIFY-1). No unforgeability is assumed here.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub uninterp spec fn valid_public_key(bytes: [u8; 32]) -> bool;
pub uninterp spec fn valid_signature(author: [u8; 32], message: Seq<u8>, signature: [u8; 64]) -> bool;

// TRUST ED25519-TYPE-1: opaque parsed verifying key of the pinned ed25519-dalek backend.
#[verifier::external_body]
#[derive(Debug)]
pub(crate) struct EdKey {
    inner: ed25519_dalek::VerifyingKey,
}

impl EdKey {
    pub uninterp spec fn author_bytes(&self) -> [u8; 32];

    // TRUST ED25519-KEY-1: exact from_bytes acceptance and corresponding key bytes.
    #[verifier::external_body]
    pub(crate) fn from_bytes(bytes: &[u8; 32]) -> (out: Option<Self>)
        ensures
            (out is Some) == valid_public_key(*bytes),
            out is Some ==> out->Some_0.author_bytes() == *bytes,
    {
        ed25519_dalek::VerifyingKey::from_bytes(bytes)
            .ok()
            .map(|inner| Self { inner })
    }

    // TRUST ED25519-VERIFY-1: strict verification of exactly these bytes.
    #[verifier::external_body]
    pub(crate) fn verify_strict(&self, message: &[u8], signature: &[u8; 64]) -> (out: bool)
        ensures out == valid_signature(self.author_bytes(), message@, *signature),
    {
        self.inner
            .verify_strict(message, &ed25519_dalek::Signature::from(*signature))
            .is_ok()
    }
}

} // verus!
