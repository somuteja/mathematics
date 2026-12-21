import Gaps
import Lean.Util.CollectAxioms

/-! Fail on any axiom outside the standard Lean foundation, including in helper declarations. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `Gaps |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} project declarations."

#print axioms Gaps.proposition_1a
#print axioms Gaps.proposition_1a_one
#print axioms Gaps.proposition_1a_mul
#print axioms Gaps.proposition_1a_diagonal
#print axioms Gaps.proposition_1b
#print axioms Gaps.proposition_2
#print axioms Gaps.corollary_1
#print axioms Gaps.corollary_2
#print axioms Gaps.corollary_3
#print axioms Gaps.corollary_4
#print axioms Gaps.corollary_5
#print axioms Gaps.corollary_6
#print axioms Gaps.corollary_7
#print axioms Gaps.corollary_8
#print axioms Gaps.cubic_two
#print axioms Gaps.polygamma_eq_deriv
#print axioms Gaps.cubic_logGamma
#print axioms Gaps.series_product
#print axioms Gaps.equation_1
#print axioms Gaps.infinitely_many_selected
#print axioms Gaps.infinitude_of_primes
#print axioms Gaps.cubic_series
