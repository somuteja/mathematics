import Sumsets
import Lean.Util.CollectAxioms

/-! Reject any transitive dependency outside Lean's three standard axioms.
Include auxiliary declarations and the local cited library in this check. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[`Sumsets, `Complements] do
    let mut checked : Nat := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if root.isPrefixOf mod then
        for name in data.constNames do
          for ax in ← collectAxioms name do
            unless allowed.contains ax do
              throwError "{name} uses an unexpected axiom {ax}"
          checked := checked + 1
    if checked == 0 then throwError "No declarations for {root}"
    logInfo m!"Checked the axiom dependencies of {checked} declarations in {root}."

#check Sumsets.theorem_1
#check Sumsets.theorem_2
#print axioms Sumsets.example_1
#print axioms Sumsets.example_2
#print axioms Sumsets.lemma_1
#print axioms Sumsets.lemma_2
#print axioms Sumsets.sparse
#print axioms Sumsets.lemma_3
#print axioms Sumsets.theorem_1
#print axioms Sumsets.theorem_2
