# lean-usmca (v1.0)

**Full Machine-Checked Trade Treaty Enforcement Engine for the United States–Mexico–Canada Agreement (USMCA / T-MEC) in Lean 4.**

- **59 kernel-verified theorems** across **6 USMCA chapters**
- **Zero external dependencies** (`leanprover/lean4:v4.36.0`, no Mathlib)
- **Zero `sorry`**, **Zero `native_decide`** — every proof is checked directly by the Lean 4 kernel
- **5-Tab Interactive Simulator**: open [`docs/index.html`](docs/index.html)

## Modules

| Module | Treaty Scope | Theorems | Key Proven Theorems |
| --- | --- | --- | --- |
| `Usmca/Chapter4_AutoOrigin.lean` | Chapter 4, Appendix to Annex 4-B (Automotive Rules of Origin) | 15 | `preferential_zero_tariff_iff`, `rvc_one_pct_cliff_passenger`, `rvc_one_pct_cliff_light_truck`, `steel_one_pct_cliff`, `aluminum_one_pct_cliff`, `lvc_one_pct_cliff_passenger`, `lvc_one_pct_cliff_light_truck`, `wage_one_cent_cliff`, `light_truck_stricter_than_passenger`, `classification_cliff_42_lvc` |
| `Usmca/Chapter14_Investment.lean` | Chapter 14, Annexes 14-C / 14-D / 14-E (ISDS Legacy Sunset & Mexico Covered Contracts) | 8 | `legacy_nafta_isds_expired_after_july_2023`, `us_canada_post_legacy_isds_eliminated`, `us_mexico_general_requires_30_months`, `us_mexico_general_allowed_at_30_months`, `annex14E_bypasses_30_month_exhaustion`, `domestic_investor_cannot_bring_isds`, `legacy_window_allows_before_sunset`, `annex14E_privileged_sectors_iff` |
| `Usmca/Chapter19_DigitalTrade.lean` | Chapter 19 (Digital Trade: Arts. 19.3, 19.11, 19.12, 19.16) | 8 | `compliant_iff_no_violations`, `nonzero_duty_violates_art19_3`, `unjustified_data_block_violates_art19_11`, `public_policy_exception_saves_art19_11`, `forced_localization_strict_violation`, `unjustified_source_code_mandate_violates_art19_16`, `judicial_remediation_saves_art19_16`, `violation_count_upper_bound` |
| `Usmca/Chapter23_RapidResponseLabor.lean` | Chapter 23 & Annex 31-A (Facility-Specific Rapid Response Labor Mechanism — RRM) | 10 | `timely_remediation_blocks_suspension`, `non_covered_facility_immune`, `no_denial_of_rights_no_remedy`, `first_offense_suspends_tariff_only`, `second_offense_adds_penalties`, `repeat_offense_unlocks_border_block`, `border_block_iff_repeat_unremediated`, `remedy_severity_monotone_in_priors`, `late_review_escalates_to_panel`, `statutory_rrm_timeline_exact` |
| `Usmca/Chapter31_DisputeSettlement.lean` | Chapter 31 (State-to-State Dispute Settlement & Equivalent-Effect Retaliation) | 10 | `retaliation_bounded_by_harm`, `retaliation_bounded_by_proposal`, `retaliation_zero_if_compliant`, `retaliation_zero_if_no_breach`, `retaliation_zero_if_invalid_panel`, `proposed_within_harm_fully_authorized`, `excessive_retaliation_capped_at_harm`, `total_dispute_timeline_bounds`, `perishable_goods_max_timeline_255`, `authorized_retaliation_pos_iff` |
| `Usmca/Chapter34_Review2026.lean` | Chapter 34, Art. 34.7 (2026 Joint Review & 16-Year Sunset Clause) | 8 | `unanimous_2026_extends_to_2042`, `single_dissent_2026_locks_annual_review`, `terminated_is_absorbing`, `annual_review_without_unanimity_reaches_sunset`, `no_unanimity_2026_to_2035_guarantees_2036_termination`, `late_unanimity_rescues_before_sunset` |

## Verify Locally

```bash
lake clean && lake build
```

## License

MIT License. Copyright (c) 2026 Santiago Beristain / Paramant.
