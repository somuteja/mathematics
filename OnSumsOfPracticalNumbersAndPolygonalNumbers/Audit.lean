import Polygonal
import Lean.Util.CollectAxioms

/-! Check the axioms of every declaration in the project, including auxiliary proofs. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Polygonal |>.isPrefixOf mod then
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#check Practical.theorem_1
#check Practical.theorem_2
#check Practical.proposition_12a
#check Practical.proposition_12b

#print axioms Practical.stewart_sierpinski
#print axioms Practical.theorem_1
#print axioms Practical.theorem_2
#print axioms Practical.theorem_2_positive
#print axioms Practical.lemma_3
#print axioms Practical.lemma_4
#print axioms Practical.lemma_5
#print axioms Practical.lemma_6
#print axioms Practical.lemma_7
#print axioms Practical.lemma_8
#print axioms Practical.lemma_9
#print axioms Practical.lemma_10
#print axioms Practical.lemma_11
#print axioms Practical.proposition_12a
#print axioms Practical.infinitely_many_orders
#print axioms Practical.exceptions_finite
#print axioms Practical.lower_bound_E
#print axioms Practical.proposition_12b
#print axioms Practical.eleven_not_twoSum
#print axioms Practical.twenty_three_not_twoSum
