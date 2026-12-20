import Coefficients
import Lean.Util.CollectAxioms

/-! Fail on any axiom outside the standard Lean foundation, including in helper declarations. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Coefficients |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#print axioms Coefficients.proposition_2_1
#print axioms Coefficients.Exactly.card
#print axioms Coefficients.lemma_2_2
#print axioms Coefficients.lemma_2_3_a
#print axioms Coefficients.lemma_2_3_b
#print axioms Coefficients.lemma_2_3_c
#print axioms Coefficients.theorem_2_4
#print axioms Coefficients.coefficient_surjective
#print axioms Coefficients.lemma_3_1
#print axioms Coefficients.H_isGreatest
#print axioms Coefficients.theorem_4_1
#print axioms Coefficients.corollary_4_2
#print axioms Coefficients.squarefree_lower
#print axioms Coefficients.theorem_4_3
#print axioms Coefficients.corollary_4_4
