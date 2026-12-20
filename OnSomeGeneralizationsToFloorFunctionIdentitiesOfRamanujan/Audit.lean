import RamanujanFloors
import Lean.Util.CollectAxioms

/-! Audit every declaration in the paper, including private proof helpers. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RamanujanFloors).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
      logInfo m!"{mod}   {data.constNames.size} declarations"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Checked {count} declarations."

open RamanujanFloors
#check theorem1_increasing
#check theorem1_decreasing
#check theorem1_increasing_chain
#check theorem1_decreasing_chain
#check theorem1_counterexample
#check theorem1_decreasing_counterexample
#check theorem2
#check theorem3
#check corollary4
#check corollary5
#check corollary6
#check corollary7
#check lemma8
#check lemma9
#check lemma10
#check ramanujan1
#check ramanujan2
#check ramanujan3
#print axioms theorem1_increasing
#print axioms theorem1_decreasing
#print axioms theorem2
#print axioms theorem3
