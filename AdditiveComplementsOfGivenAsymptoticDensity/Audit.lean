import Complements
import Lean.Util.CollectAxioms

/-! Check the axioms of every declaration in the project, including auxiliary proofs. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Complements |>.isPrefixOf mod then
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#check Complements.theorem_1_2
#check Complements.finite_complement_iff
#check Complements.theorem_1_3
#check Complements.prescribed_order
#print axioms Complements.theorem_1_2
#print axioms Complements.finite_complement_iff
#print axioms Complements.theorem_1_3
#print axioms Complements.prescribed_order
#print axioms Complements.lemma_2_1
#print axioms Complements.property_i
#print axioms Complements.property_ii
#print axioms Complements.corollary_2_2
#print axioms Complements.lemma_3_1
#print axioms Complements.property_iii
#print axioms Complements.self_complement

#check Complements.Paper.theorem_1_2
#check Complements.Paper.theorem_1_3
#check Complements.Paper.successive_minimum
#check Complements.Paper.rational_case
#check Complements.Paper.irrational_case
#print axioms Complements.Paper.theorem_1_2
#print axioms Complements.Paper.theorem_1_3
#print axioms Complements.Paper.greedy_density
#print axioms Complements.Paper.successive_minimum
#print axioms Complements.Paper.rational_case
#print axioms Complements.Paper.irrational_case
#print axioms Complements.Paper.density_powers_add
