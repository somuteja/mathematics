import Practical
import Lean.Util.CollectAxioms

/-! Check the axioms of every declaration in the project, including auxiliary proofs. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Practical |>.isPrefixOf mod then
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#check Practical.main
#print axioms Practical.main
#print axioms Practical.stewart_sierpinski
#print axioms Practical.strong_order
#print axioms Practical.cyclotomic_bound
#print axioms Practical.B.E_mem
#print axioms Practical.gap_liminf_real
