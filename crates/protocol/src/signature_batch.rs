//! Public journal and native relation for the external Signature Guest.
use crate::{
    ProtocolVersion, SignaturePolicy, SignatureProofVersion, SigningKey,
    key_reveal::{KeyRevealSidecar, MAX_KEY_REVEALS_PER_CANDIDATE},
    normal::{BID_SIGNING, BLOCK_SIGNING, MAX_REPLAY_SIGNATURE_COUNT, Obligations, ReplayInputs},
    signature::verify_ml_dsa_65,
};
use alloy_primitives::{B256, Keccak256, keccak256};
use anyhow::{Context, Result, ensure};
use ml_dsa::{MlDsa65, VerifyingKey};
use tree_hash::TreeHash;

pub const SIGNATURE_PUBLIC_VALUES_BYTES: usize = 152;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignaturePublicValues {
    pub network_instance_id: B256,
    pub protocol_version: ProtocolVersion,
    pub signature_proof_version: SignatureProofVersion,
    pub start_height: u64,
    pub end_height: u64,
    pub parent_block_id: B256,
    pub last_block_id: B256,
    pub auth_list_commitment: B256,
}

impl SignaturePublicValues {
    pub fn encode(self) -> [u8; SIGNATURE_PUBLIC_VALUES_BYTES] {
        let mut out = [0; SIGNATURE_PUBLIC_VALUES_BYTES];
        out[0..32].copy_from_slice(&self.network_instance_id.0);
        out[32..36].copy_from_slice(&self.protocol_version.0.to_be_bytes());
        out[36..40].copy_from_slice(&self.signature_proof_version.0.to_be_bytes());
        out[40..48].copy_from_slice(&self.start_height.to_be_bytes());
        out[48..56].copy_from_slice(&self.end_height.to_be_bytes());
        out[56..88].copy_from_slice(&self.parent_block_id.0);
        out[88..120].copy_from_slice(&self.last_block_id.0);
        out[120..152].copy_from_slice(&self.auth_list_commitment.0);
        out
    }

    pub fn decode(raw: &[u8]) -> Result<Self> {
        ensure!(
            raw.len() == SIGNATURE_PUBLIC_VALUES_BYTES,
            "incorrect signature journal length"
        );
        let value = Self {
            network_instance_id: B256::from_slice(&raw[0..32]),
            protocol_version: ProtocolVersion(u32::from_be_bytes(raw[32..36].try_into()?)),
            signature_proof_version: SignatureProofVersion(u32::from_be_bytes(
                raw[36..40].try_into()?,
            )),
            start_height: u64::from_be_bytes(raw[40..48].try_into()?),
            end_height: u64::from_be_bytes(raw[48..56].try_into()?),
            parent_block_id: B256::from_slice(&raw[56..88]),
            last_block_id: B256::from_slice(&raw[88..120]),
            auth_list_commitment: B256::from_slice(&raw[120..152]),
        };
        value.validate()?;
        Ok(value)
    }

    pub fn context_id(self) -> B256 {
        let mut hash = Keccak256::new();
        hash.update(keccak256(b"METIS_SIGNATURE_CONTEXT_V1"));
        hash.update(self.encode());
        hash.finalize()
    }

    fn validate(self) -> Result<()> {
        ensure!(
            self.network_instance_id != B256::ZERO
                && self.protocol_version.rules().is_ok()
                && self.signature_proof_version == SignatureProofVersion::V1
                && self.parent_block_id != B256::ZERO
                && self.last_block_id != B256::ZERO
                && self.auth_list_commitment != B256::ZERO
                && self.start_height != 0
                && self.end_height >= self.start_height,
            "invalid signature context"
        );
        Ok(())
    }
}

pub fn initial_auth_list_commitment(
    network: B256,
    protocol_version: ProtocolVersion,
    start: u64,
    end: u64,
    parent: B256,
) -> B256 {
    let mut hash = Keccak256::new();
    hash.update(keccak256(b"METIS_AUTH_LIST"));
    hash.update(network);
    hash.update(protocol_version.0.to_be_bytes());
    hash.update(start.to_be_bytes());
    hash.update(end.to_be_bytes());
    hash.update(parent);
    hash.finalize()
}

pub fn append_auth_height(prior: B256, height: u64, roots: &[[u8; 32]]) -> Result<B256> {
    ensure!(
        (1..=MAX_REPLAY_SIGNATURE_COUNT + usize::from(MAX_KEY_REVEALS_PER_CANDIDATE))
            .contains(&roots.len()),
        "invalid obligation count"
    );
    let mut hash = Keccak256::new();
    hash.update(prior);
    hash.update(height.to_be_bytes());
    hash.update([u8::try_from(roots.len())?]);
    hash.update(roots.as_flattened());
    Ok(hash.finalize())
}

/// A key of the Batch, with what verifying under it derives from its bytes.
struct Signer {
    key: SigningKey,
    id: [u8; 32],
    expanded: VerifyingKey<MlDsa65>,
}

/// Checks the signatures of the obligations a journal commits to, given as they
/// are and not with the records they come from. The block and its parent of
/// every height are among them, so the journal's endpoints are checked as well.
///
/// What an obligation says of its record is not. The caller must authenticate
/// `auth_list_commitment` against the records, by
/// [`ReplayInputs::auth_roots`]: DA replay does, with all that
/// [`SignatureBatchVerifier`] checks of a record.
pub struct ObligationVerifier {
    expected: SignaturePublicValues,
    policy: SignaturePolicy,
    enrollment: SignaturePolicy,
    /// The validator signs every height, and few sequencers win the Bids.
    signers: Vec<Signer>,
    height: u64,
    parent: B256,
    auth: B256,
}

impl ObligationVerifier {
    pub fn new(
        expected: SignaturePublicValues,
        approved_signature_version: SignatureProofVersion,
    ) -> Result<Self> {
        expected.validate()?;
        ensure!(
            expected.signature_proof_version == approved_signature_version,
            "unexpected signature proof version or network"
        );
        Ok(Self {
            policy: SignaturePolicy::signing(expected.protocol_version)?,
            enrollment: SignaturePolicy::enrollment(expected.protocol_version)?,
            signers: Vec::new(),
            height: expected.start_height - 1,
            parent: expected.parent_block_id,
            auth: initial_auth_list_commitment(
                expected.network_instance_id,
                expected.protocol_version,
                expected.start_height,
                expected.end_height,
                expected.parent_block_id,
            ),
            expected,
        })
    }

    /// Checks the obligations of the next height. The borrowed public keys and
    /// signatures must be provided in Bid, Result order. PoPs follow the
    /// candidate order up to the outcome committed by the record.
    pub fn push(
        &mut self,
        obligations: &Obligations,
        keys: &[&SigningKey],
        signatures: &[&[u8]],
        reveals: &[KeyRevealSidecar],
    ) -> Result<()> {
        let height = self.height.checked_add(1).context("height overflow")?;
        let Obligations {
            statements,
            reveals: pops,
        } = obligations;
        // One order, so that a commitment has one reading: a Bid or the block
        // comes first, nothing but the block follows a Bid, and only key
        // reveals follow the block.
        let block = match &statements[..] {
            [block] => block,
            [bid, block] if bid.purpose == BID_SIGNING => block,
            _ => anyhow::bail!("invalid order of signature obligations"),
        };
        ensure!(
            block.purpose == BLOCK_SIGNING,
            "invalid order of signature obligations"
        );
        ensure!(
            height <= self.expected.end_height
                && statements.iter().all(|s| {
                    s.height == height
                        && s.instance == self.expected.network_instance_id.0
                        && s.parent_id == self.parent.0
                }),
            "obligation outside signature context"
        );
        ensure!(
            statements.len() == keys.len() && statements.len() == signatures.len(),
            "incomplete signature witness"
        );
        for ((statement, key), signature) in statements.iter().zip(keys).zip(signatures) {
            let known = self.signers.iter().position(|signer| signer.key == **key);
            let index = match known {
                Some(index) => index,
                None => {
                    self.signers.push(Signer {
                        key: (*key).clone(),
                        id: key.id(self.expected.network_instance_id.0),
                        expanded: self.policy.parse(key).context("invalid native signature")?,
                    });
                    self.signers.len() - 1
                }
            };
            let signer = &self.signers[index];
            ensure!(
                signer.id == statement.key_id,
                "signature witness KeyID mismatch"
            );
            ensure!(
                verify_ml_dsa_65(&signer.expanded, &statement.digest, signature),
                "invalid native signature"
            );
        }
        ensure!(pops.len() == reveals.len(), "incomplete key reveal witness");
        let mut roots: Vec<_> = statements.iter().map(|s| s.tree_hash_root().0).collect();
        for (statement, witness) in pops.iter().zip(reveals) {
            statement.verify(&self.enrollment, witness)?;
            roots.push(statement.tree_hash_root().0);
        }
        self.auth = append_auth_height(self.auth, height, &roots)?;
        self.parent = block.object_id.into();
        self.height = height;
        Ok(())
    }

    pub fn finish(self) -> Result<SignaturePublicValues> {
        ensure!(
            self.height == self.expected.end_height
                && self.parent == self.expected.last_block_id
                && self.auth == self.expected.auth_list_commitment,
            "signature range endpoint or commitment mismatch"
        );
        Ok(self.expected)
    }
}

/// Checks signatures and exact journal contents for one complete range, from
/// its records. The caller supplies the signature proof version pinned by the
/// approved program. State authentication must independently match the journal
/// against the obligations derived from the historical parent roles.
pub struct SignatureBatchVerifier<'a> {
    schedule: crate::ReplaySchedule<'a>,
    obligations: ObligationVerifier,
    parent_time: Option<u64>,
}

impl<'a> SignatureBatchVerifier<'a> {
    pub fn new(
        expected: SignaturePublicValues,
        approved_signature_version: SignatureProofVersion,
        schedule: crate::ReplaySchedule<'a>,
    ) -> Result<Self> {
        ensure!(
            expected.network_instance_id == schedule.network(),
            "unexpected signature proof version or network"
        );
        Ok(Self {
            schedule,
            obligations: ObligationVerifier::new(expected, approved_signature_version)?,
            parent_time: None,
        })
    }

    /// Checks a height before advancing; see [`ObligationVerifier::push`].
    pub fn push(
        &mut self,
        inputs: &ReplayInputs,
        keys: &[&SigningKey],
        signatures: &[&[u8]],
        reveals: &[KeyRevealSidecar],
    ) -> Result<()> {
        let ObligationVerifier {
            expected,
            height,
            parent,
            ..
        } = &self.obligations;
        let height = height.checked_add(1).context("height overflow")?;
        ensure!(
            height <= expected.end_height
                && inputs.header.height == height
                && inputs.body.context.height == height
                && inputs.header.network_instance_id == expected.network_instance_id.0
                && inputs.body.context.network_instance_id == expected.network_instance_id.0
                && inputs.body.context.protocol_version == expected.protocol_version
                && inputs.header.parent_id == parent.0
                && inputs.body.context.parent.block_id == parent.0
                && self
                    .parent_time
                    .is_none_or(|time| time == inputs.body.context.parent.time),
            "record outside signature context"
        );
        inputs.verify_scheduled_time(self.schedule)?;
        inputs.verify_body_commitments()?;
        self.obligations
            .push(&inputs.signature_obligations()?, keys, signatures, reveals)?;
        self.parent_time = Some(inputs.header.time);
        Ok(())
    }

    pub fn finish(self) -> Result<SignaturePublicValues> {
        self.obligations.finish()
    }
}

/// The recursive Guest verifies each child proof and its program/VK before
/// passing its decoded journal to this relation. The supplied roots are
/// untrusted and are authenticated against that child's commitment.
pub struct SignatureAggregation {
    expected: SignaturePublicValues,
    height: u64,
    parent: B256,
    auth: B256,
}

impl SignatureAggregation {
    pub fn new(expected: SignaturePublicValues) -> Result<Self> {
        expected.validate()?;
        Ok(Self {
            expected,
            height: expected.start_height - 1,
            parent: expected.parent_block_id,
            auth: initial_auth_list_commitment(
                expected.network_instance_id,
                expected.protocol_version,
                expected.start_height,
                expected.end_height,
                expected.parent_block_id,
            ),
        })
    }

    pub fn push_child(
        &mut self,
        child: SignaturePublicValues,
        roots_by_height: &[Vec<[u8; 32]>],
    ) -> Result<()> {
        child.validate()?;
        ensure!(
            child.network_instance_id == self.expected.network_instance_id
                && child.protocol_version == self.expected.protocol_version
                && child.signature_proof_version == self.expected.signature_proof_version
                && self.height.checked_add(1) == Some(child.start_height)
                && child.end_height <= self.expected.end_height
                && child.parent_block_id == self.parent,
            "discontinuous signature proof context"
        );
        ensure!(
            u64::try_from(roots_by_height.len())? == child.end_height - child.start_height + 1,
            "incomplete child obligation roots"
        );
        let mut child_auth = initial_auth_list_commitment(
            child.network_instance_id,
            child.protocol_version,
            child.start_height,
            child.end_height,
            child.parent_block_id,
        );
        let mut auth = self.auth;
        for (height, roots) in (child.start_height..=child.end_height).zip(roots_by_height) {
            child_auth = append_auth_height(child_auth, height, roots)?;
            auth = append_auth_height(auth, height, roots)?;
        }
        ensure!(
            child_auth == child.auth_list_commitment,
            "child obligation commitment mismatch"
        );
        self.auth = auth;
        self.height = child.end_height;
        self.parent = child.last_block_id;
        Ok(())
    }

    pub fn finish(self) -> Result<SignaturePublicValues> {
        ensure!(
            self.height == self.expected.end_height
                && self.parent == self.expected.last_block_id
                && self.auth == self.expected.auth_list_commitment,
            "signature aggregation endpoint or commitment mismatch"
        );
        Ok(self.expected)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Hash, HeaderRoot, derive_block_id,
        normal::{KeyRevealAuthStatement, ReplayRecord},
    };

    struct Case {
        obligations: Obligations,
        keys: Vec<SigningKey>,
        signatures: Vec<Vec<u8>>,
        reveals: Vec<KeyRevealSidecar>,
        journal: SignaturePublicValues,
    }

    impl Case {
        fn new(raw: &[u8]) -> Self {
            let record = ReplayRecord::decode_canonical(raw).unwrap();
            let inputs = record.replay_inputs();
            let obligations = inputs.signature_obligations().unwrap();
            let network = B256::from(record.header.network_instance_id);
            let version = record.body.context.protocol_version;
            let height = record.header.height;
            let parent = B256::from(record.header.parent_id);
            let auth = initial_auth_list_commitment(network, version, height, height, parent);
            let last = derive_block_id(HeaderRoot(Hash(inputs.header.tree_hash_root().0)));
            Self {
                obligations,
                keys: record.signer_keys.to_vec(),
                signatures: record.signatures().iter().map(|s| s.to_vec()).collect(),
                reveals: record.key_reveal_witnesses.to_vec(),
                journal: SignaturePublicValues {
                    network_instance_id: network,
                    protocol_version: version,
                    signature_proof_version: SignatureProofVersion(1),
                    start_height: height,
                    end_height: height,
                    parent_block_id: parent,
                    last_block_id: last.0.0.into(),
                    auth_list_commitment: append_auth_height(
                        auth,
                        height,
                        &inputs.auth_roots().unwrap(),
                    )
                    .unwrap(),
                },
            }
        }

        fn verify(&self) -> Result<SignaturePublicValues> {
            let mut verifier = ObligationVerifier::new(self.journal, SignatureProofVersion(1))?;
            let keys: Vec<_> = self.keys.iter().collect();
            let signatures: Vec<_> = self.signatures.iter().map(Vec::as_slice).collect();
            verifier.push(&self.obligations, &keys, &signatures, &self.reveals)?;
            verifier.finish()
        }
    }

    const NORMAL: &[u8] = include_bytes!("../../../spec/testvectors/normal.ssz");

    fn rejects(why: &str, change: impl Fn(&mut Case)) {
        let mut case = Case::new(NORMAL);
        change(&mut case);
        assert_eq!(case.verify().unwrap_err().to_string(), why);
    }

    #[test]
    fn obligations_are_checked_without_their_record() {
        use ssz::{Decode, Encode};
        let mut case = Case::new(NORMAL);
        assert_eq!(case.obligations.statements.len(), 2);
        assert_eq!(case.verify().unwrap(), case.journal);

        let encoded = case.obligations.as_ssz_bytes();
        case.obligations = Obligations::from_ssz_bytes(&encoded).unwrap();
        assert_eq!(case.verify().unwrap(), case.journal);
    }

    /// A Guest that sees no record takes the obligations from its prover: each
    /// change must end in an error, here or against the commitment.
    #[test]
    fn a_changed_obligation_list_is_refused() {
        const ORDER: &str = "invalid order of signature obligations";
        const CONTEXT: &str = "obligation outside signature context";
        const COMMITMENT: &str = "signature range endpoint or commitment mismatch";

        // Without the Bid, whose signature is then not asked for.
        rejects(COMMITMENT, |c| {
            c.obligations.statements.remove(0);
            c.keys.remove(0);
            c.signatures.remove(0);
        });
        // Without the block, and with either twice or first.
        rejects(ORDER, |c| {
            c.obligations.statements.pop();
            c.keys.pop();
            c.signatures.pop();
        });
        rejects(ORDER, |c| c.obligations.statements.swap(0, 1));
        for i in 0..2 {
            rejects(ORDER, |c| {
                let again = c.obligations.statements[i].clone();
                c.obligations.statements.push(again);
            });
        }
        rejects(ORDER, |c| c.obligations.statements.clear());

        // Another purpose for the statement that has the place of the block.
        rejects(ORDER, |c| c.obligations.statements[1].purpose = BID_SIGNING);
        rejects(ORDER, |c| {
            c.obligations.statements[1].purpose = crate::key_reveal::KEY_REVEAL_POP_SIGNING
        });

        for i in 0..2 {
            rejects(CONTEXT, |c| c.obligations.statements[i].height += 1);
            rejects(CONTEXT, |c| c.obligations.statements[i].instance[0] ^= 1);
            rejects(CONTEXT, |c| c.obligations.statements[i].parent_id[0] ^= 1);
            rejects("invalid native signature", |c| {
                c.obligations.statements[i].digest[0] ^= 1
            });
            rejects("signature witness KeyID mismatch", |c| {
                c.obligations.statements[i].key_id[0] ^= 1
            });
            // Fields that no signature covers are in the commitment.
            rejects(COMMITMENT, |c| {
                c.obligations.statements[i].object_id[0] ^= 1
            });
        }
        rejects(COMMITMENT, |c| c.journal.last_block_id.0[0] ^= 1);
        rejects(COMMITMENT, |c| c.journal.auth_list_commitment.0[0] ^= 1);
        rejects(CONTEXT, |c| c.journal.parent_block_id.0[0] ^= 1);

        // A key reveal that is not in the record, with its witness or without.
        let extra = |c: &mut Case| {
            c.obligations.reveals.push(KeyRevealAuthStatement::of(
                c.obligations.statements[1].clone(),
            ));
        };
        rejects("incomplete key reveal witness", extra);
    }
}
