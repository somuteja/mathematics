import Results
import Lean.Util.CollectAxioms

/-! Check the axioms of every declaration in the project, including auxiliary proofs. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Results |>.isPrefixOf mod then
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#check Practical.quadratic_criterion
#check Practical.corollary_2_5
#check Practical.theorem_3_3
#print axioms Practical.stewart_sierpinski
#print axioms Practical.hensel_step
#print axioms Practical.lemma_2_1
#print axioms Practical.lemma_2_2
#print axioms Practical.lemma_2_2_tendsto
#print axioms Practical.theorem_2_3
#print axioms Practical.quadratic_criterion
#print axioms Practical.lemma_2_4
#print axioms Practical.corollary_2_5
#print axioms Practical.lemma_3_1
#print axioms Practical.lemma_3_2
#print axioms Practical.theorem_3_3
