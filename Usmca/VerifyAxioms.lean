import Usmca

/-!
# Trusted Computing Base (TCB) Axiom Audit

Runs Lean's kernel `#print axioms` command on headline theorems across all 6 USMCA
chapters in `lean-usmca` to certify that NO theorem depends on `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axioms.

Run via:
```bash
lake env lean Usmca/VerifyAxioms.lean
```
-/

#print axioms Usmca.Chapter4.preferential_zero_tariff_iff
#print axioms Usmca.Chapter4.classification_cliff_42_lvc
#print axioms Usmca.Chapter14.us_canada_post_legacy_isds_eliminated
#print axioms Usmca.Chapter14.annex14E_bypasses_30_month_exhaustion
#print axioms Usmca.Chapter19.compliant_iff_no_violations
#print axioms Usmca.Chapter19.forced_localization_strict_violation
#print axioms Usmca.Chapter23.timely_remediation_blocks_suspension
#print axioms Usmca.Chapter23.border_block_iff_repeat_unremediated
#print axioms Usmca.Chapter31.retaliation_bounded_by_harm
#print axioms Usmca.Chapter31.excessive_retaliation_capped_at_harm
#print axioms Usmca.Chapter34.unanimous_2026_extends_to_2042
#print axioms Usmca.Chapter34.no_unanimity_2026_to_2035_guarantees_2036_termination
