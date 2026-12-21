import ShiftedPrimes
import Lean.Util.CollectAxioms

/-! Audit every declaration in the paper, including private proof helpers. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ShiftedPrimes).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
      logInfo m!"{mod}   {data.constNames.size} declarations"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Checked {count} declarations."

open ShiftedPrimes
#print primes
#print smooth
#check incidence
#check average
#check lemma1
#print axioms lemma1
