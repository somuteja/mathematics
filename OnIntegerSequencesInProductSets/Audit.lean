import ProductSets
import Lean.Util.CollectAxioms

/-! Fail if any project declaration depends on an axiom outside the usual three. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ProductSets).isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
      logInfo m!"{mod}   {data.constNames.size} declarations"
  unless count > 0 do throwError "No ProductSets declarations found"
  logInfo m!"Checked {count} declarations."

#check ProductSets.Block
#print ProductSets.UniformBound
#check ProductSets.theorem_2_8
#check ProductSets.all_lengths
#check ProductSets.corollary_2_2
#check ProductSets.corollary_2_4
#check ProductSets.corollary_2_6
#check ProductSets.lemma_2_7
#check ProductSets.fibonacci_bound
#check ProductSets.fibonacci_sharp
#check ProductSets.complex_fibonacci_bound
#print ProductSets.BHV
#check ProductSets.theorem_3_4
#print axioms ProductSets.theorem_2_8
#print axioms ProductSets.fibonacci_bound
#print axioms ProductSets.fibonacci_sharp
#print axioms ProductSets.complex_fibonacci_bound
#print axioms ProductSets.theorem_3_4
