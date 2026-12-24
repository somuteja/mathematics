import SumsetsII
import Lean.Util.CollectAxioms

/-! Check the transitive dependencies of every declaration in the imported
local modules. This includes generated and private declarations. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[`SumsetsII, `Sumsets, `Complements] do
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

#check SumsetsII.theorem_1
#check SumsetsII.theorem_1_finset
#check SumsetsII.lemma_2_1
#check SumsetsII.counterexample_densities
#print axioms SumsetsII.block_formula
#print axioms SumsetsII.lemma_2_1_general
#print axioms SumsetsII.counterexample_densities
#print axioms SumsetsII.lemma_2_1_as_printed_false
#print axioms SumsetsII.lemma_2_1
#print axioms SumsetsII.lemma_2_2
#print axioms SumsetsII.lemma_2_3
#print axioms SumsetsII.lemma_2_4
#print axioms SumsetsII.lemma_2_5
#print axioms SumsetsII.theorem_1_finset
#print axioms SumsetsII.theorem_1
