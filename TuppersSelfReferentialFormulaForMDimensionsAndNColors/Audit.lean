import Tupper
import Lean.Util.CollectAxioms

/-! Fail if any project declaration depends on an axiom outside the usual three. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Tupper).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
      logInfo m!"{mod}   {data.constNames.size} declarations"
  unless count > 0 do throwError "No Tupper declarations found"
  logInfo m!"Checked {count} declarations."

#check Tupper.theorem1
#print axioms Tupper.lemma2
#print axioms Tupper.lemma3
#print axioms Tupper.theorem1
#print axioms Tupper.coloured_object
#print axioms Tupper.original
#print axioms Tupper.three_colours
#print axioms Tupper.Figures.figure1
#print axioms Tupper.Figures.figures2_and_3
