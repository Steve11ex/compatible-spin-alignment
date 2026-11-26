import ThreeQubitMajorization
import Lean.Util.CollectAxioms

open Lean Elab Command
open ThreeQubitMajorization

/- These are the two exact master propositions. Printing a definition checks
the statement, and does not constitute a proof of that proposition. -/
#print Manuscript.AllThree
#print Manuscript.UniformFour

/-- Fail the verification process if a listed result is not a theorem or if
any transitive dependency uses a nonstandard axiom (including sorryAx). -/
elab "#audit_theorem " id:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  unless (env.find? name).any (fun info => info matches .thmInfo _) do
    throwError "Expected a theorem declaration: {name}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let deps ← Lean.collectAxioms name
  for dep in deps do
    unless allowed.contains dep do
      throwError "Unexpected axiom {dep} in the proof of {name}"
  logInfo m!"Verified {name}. Axioms: {deps.toList}"

#audit_theorem spectrumMajorized_iff
#audit_theorem paper_symmetric
#audit_theorem paper_two_body
#audit_theorem paper_replacement
#audit_theorem Manuscript.allThree_bySize
#audit_theorem Manuscript.allThree_pairLayer
#audit_theorem Manuscript.output3_aligned_diagonal
#audit_theorem Manuscript.four_downsets
#audit_theorem Manuscript.fourth_advantage_split
#audit_theorem WeightReduction.match_weights
#audit_theorem WeightReduction.matched_order
#audit_theorem WeightReduction.single_excess_unique
#audit_theorem WeightReduction.fourth_prefix_split
#audit_theorem FourQubitPairs.four_bias_tail
#audit_theorem FourQubitPairs.four_bias_tail_sharp
#audit_theorem Manuscript.spin_four_identity
#audit_theorem Manuscript.tripleSum_sub_input_psd
#audit_theorem Manuscript.pairSum_lower
#audit_theorem Manuscript.pairSum_aligned_diagonal
#audit_theorem Manuscript.pairLevel_multiplicities
#audit_theorem Manuscript.flat_prefix_certificate
#audit_theorem Manuscript.matching_positive_tail

/- Appendix A.1 is paper_two_body above. The following are the
remaining numbered appendix statements and their algebraic ingredients. -/
#audit_theorem simplex_key_lemma
#audit_theorem det_M_even
#audit_theorem M_even_posSemidef
#audit_theorem witnessZ_dominates_B1_rot
#audit_theorem Appendices.cross_bound
#audit_theorem lin_audenaert_multipartite
#audit_theorem ref_assisted_qubit_op_ineq
#audit_theorem ref_assisted_three_qubit_top_kink
#audit_theorem Appendices.overlapping_marginals
#audit_theorem Appendices.rankOne_basis
#audit_theorem Appendices.reference_two
