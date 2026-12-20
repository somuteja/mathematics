import DivisorDensity
import Lean.Util.CollectAxioms

/-! Fail on any axiom outside the standard Lean foundation, including in helper declarations. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `DivisorDensity |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#print axioms DivisorDensity.theorem_3_6
#print axioms DivisorDensity.natural_density
#print axioms DivisorDensity.replace_primes
#print axioms DivisorDensity.exists_primes
#print axioms DivisorDensity.lemma_3_1
#print axioms DivisorDensity.modulus_dvd
#print axioms DivisorDensity.lemma_3_3
#print axioms DivisorDensity.lemma_3_4
#print axioms DivisorDensity.density_half
