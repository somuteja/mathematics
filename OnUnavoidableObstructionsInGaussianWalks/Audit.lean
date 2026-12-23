import GaussianWalks
import Lean.Util.CollectAxioms

/-! Check the axioms of every declaration in the project, including auxiliary proofs. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `GaussianWalks |>.isPrefixOf mod then
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#check GaussianWalks.unavoidable_iff
#check GaussianWalks.theorem_2_6_corrected
#print axioms GaussianWalks.step_iff
#print axioms GaussianWalks.divisor
#print axioms GaussianWalks.of_dvd
#print axioms GaussianWalks.theorem_2_1
#print axioms GaussianWalks.unavoidable_iff
#print axioms GaussianWalks.infinite_iff
#print axioms GaussianWalks.lemma_2_2
#print axioms GaussianWalks.lemma_2_3
#print axioms GaussianWalks.corollary_2_4
#print axioms GaussianWalks.theorem_2_5
#print axioms GaussianWalks.exact_count
#print axioms GaussianWalks.theorem_2_6_corrected
#print axioms GaussianWalks.theta_spec
#print axioms GaussianWalks.printed_counterexample
#print axioms GaussianWalks.example_20
#print axioms GaussianWalks.corollary_2_7
#print axioms GaussianWalks.question_2
#print axioms GaussianWalks.question_4
#print axioms GaussianWalks.question_5
