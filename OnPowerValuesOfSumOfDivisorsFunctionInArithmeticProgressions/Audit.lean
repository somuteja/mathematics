import SigmaPowers
import Lean.Util.CollectAxioms

/-! Audit every declaration in the paper, including private proof helpers. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SigmaPowers).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
      logInfo m!"{mod}   {data.constNames.size} declarations"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Checked {count} declarations."

open SigmaPowers
#print SigmaPower
#print threshold
#check lemma2
#check lemma3
#print axioms lemma2
#print axioms lemma3
#check prime_supply
#check power_selection
#check lemma4
#check theorem1
#check theorem1_progression
#check corollary1
#check infinite_of_one
#check theorem2
#print axioms lemma4
#print axioms theorem1
#print axioms corollary1
#print axioms theorem2
#check all_progressions_of_not_Q1
#check not_Q3_of_Q4
#check table_first_row
#print axioms table_first_row
