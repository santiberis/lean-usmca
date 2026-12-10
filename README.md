# lean-usmca

**Machine-checked formalization of the United States–Mexico–Canada Agreement (USMCA / T-MEC) in Lean 4.**

Zero external dependencies (`leanprover/lean4:v4.36.0`). Zero `sorry`. Every theorem is verified by the Lean 4 kernel.

## Modules

| Module | Treaty Scope | Key Proven Theorems |
| --- | --- | --- |
| `Usmca/Chapter4_AutoOrigin.lean` | Chapter 4, Appendix to Annex 4-B (Automotive Rules of Origin) | `preferential_zero_tariff_iff`, `rvc_one_pct_cliff_passenger`, `rvc_one_pct_cliff_light_truck`, `steel_one_pct_cliff`, `aluminum_one_pct_cliff`, `lvc_one_pct_cliff_passenger`, `lvc_one_pct_cliff_light_truck`, `wage_one_cent_cliff`, `light_truck_stricter_than_passenger`, `classification_cliff_42_lvc` |
| `Usmca/Chapter19_DigitalTrade.lean` | Chapter 19 (Digital Trade: Arts. 19.3, 19.11, 19.12, 19.16) | `compliant_iff_no_violations`, `nonzero_duty_violates_art19_3`, `unjustified_data_block_violates_art19_11`, `public_policy_exception_saves_art19_11`, `forced_localization_strict_violation`, `unjustified_source_code_mandate_violates_art19_16`, `judicial_remediation_saves_art19_16`, `violation_count_upper_bound` |
| `Usmca/Chapter34_Review2026.lean` | Chapter 34, Art. 34.7 (2026 Joint Review & 16-Year Sunset Clause) | `unanimous_2026_extends_to_2042`, `single_dissent_2026_locks_annual_review`, `terminated_is_absorbing`, `annual_review_without_unanimity_reaches_sunset`, `no_unanimity_2026_to_2035_guarantees_2036_termination`, `late_unanimity_rescues_before_sunset` |

## Verify Locally

```bash
lake build
```

## License

MIT License. Copyright (c) 2026 Santiago Beristain / Paramant.
