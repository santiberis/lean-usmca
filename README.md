# lean-usmca (v1.0)

**Full Machine-Checked Trade Treaty Enforcement Engine for the United States–Mexico–Canada Agreement (USMCA / T-MEC) in Lean 4.**

- **59 kernel-verified theorems** across **6 USMCA chapters**
- **Zero external dependencies** (`leanprover/lean4:v4.36.0`, no Mathlib)
- **Zero `sorry`**, **Zero `native_decide`** — every proof is checked directly by the Lean 4 kernel
- **5-Tab Interactive Simulator**: open [`docs/index.html`](docs/index.html)

## Formalization Scope: L0–L4 Ladder & Anti-Slop Guarantee

Evaluated against Michael Bommarito's **L0–L4 legal formalization taxonomy** (`compiling-the-law`), this compendium separates verifiable statutory structure and executable rules from judicial interpretation:

- **L0 (Official Source Provenance):** Verbatim verification against official government gazettes and portals, paired with formal negative controls rejecting regex false positives.
- **L1 (Statutory Graph & Live CI):** Cross-law citation auditing and a live daily DOF Reform Linter watching 321 Mexican federal statutes (`lean-latam-law`).
- **L2 (Typed Thresholds & Comparators):** 11 L0-verified strict-inequality statutory boundary holes (`< k` vs `> k`, omitting `== k`) (`lean-latam-law`).
- **L3 (Executable Statutory Rules & State Machines):** Executable 2026 MX Payroll (`lean-latam-law`), SAT RMF 2026 vs. LISR/CFF normative hierarchy (`lean-rmf-sat-mx`), 6-chapter USMCA/T-MEC trade rules (`lean-usmca`), 35-state OAS constitutional amendment and term-limit state machines (`godel-americas`), and a Paraconsistent + Bitemporal + Defeasible Legal DSL (`lean-lex` — Belnap-Dunn 4-valued `non_explosion`, two-clock `ex tunc`/`ex nunc` + retrospective cures, `lex superior` / `specialis` / `posterior`).
- **L4 (Disputed Facts & Judicial Weight — Explicit Non-Claim):** No compiler settles L4. None of these repositories claim to formalize ambiguous natural-language prose, resolve evidentiary disputes, or replace courts; every theorem proves properties of an explicit, inspectable mathematical specification.

**Zero-Red-Flag Kernel Guarantee:** Core Lean `4.36.0`, zero Mathlib, `0 sorry`, `0 native_decide`, and `0` custom axioms.

### 5-Repo Formal Law Compendium

| Repository | Bommarito Levels | Scope | Status |
| --- | --- | --- | --- |
| [`lean-latam-law`](https://github.com/santiberis/lean-latam-law) | L0, L1, L2, L3 | 340 LATAM statutes (59,013 articles), live daily DOF Reform Linter, 11 L0 boundary holes, 2026 MX Payroll | Public |
| [`godel-americas`](https://github.com/santiberis/godel-americas) | L3 | 35-state OAS constitutional amendment, supermajority quorums & term-limit state machines | Public |
| [`lean-usmca`](https://github.com/santiberis/lean-usmca) | L3 | 6-chapter USMCA / T-MEC trade treaty enforcement engine | Public (this repo) |
| `lean-rmf-sat-mx` | L3 | SAT RMF 2026 vs. LISR/LIVA/CFF ultra-vires hierarchy, RESICO lumpiness & CSD/CFDI state machines | Companion module |
| `lean-lex` | L3 (Meta-Logic) | Paraconsistent (Belnap-Dunn `non_explosion`), bitemporal (`ex tunc`/`ex nunc`), defeasible legal DSL | Companion module |

## Modules

| Module | Treaty Scope | Theorems | Key Proven Theorems |
| --- | --- | --- | --- |
| `Usmca/Chapter4_AutoOrigin.lean` | Chapter 4, Appendix to Annex 4-B (Automotive Rules of Origin) | 15 | `preferential_zero_tariff_iff`, `rvc_one_pct_cliff_passenger`, `rvc_one_pct_cliff_light_truck`, `steel_one_pct_cliff`, `aluminum_one_pct_cliff`, `lvc_one_pct_cliff_passenger`, `lvc_one_pct_cliff_light_truck`, `wage_one_cent_cliff`, `light_truck_stricter_than_passenger`, `classification_cliff_42_lvc` |
| `Usmca/Chapter14_Investment.lean` | Chapter 14, Annexes 14-C / 14-D / 14-E (ISDS Legacy Sunset & Mexico Covered Contracts) | 8 | `legacy_nafta_isds_expired_after_july_2023`, `us_canada_post_legacy_isds_eliminated`, `us_mexico_general_requires_30_months`, `us_mexico_general_allowed_at_30_months`, `annex14E_bypasses_30_month_exhaustion`, `domestic_investor_cannot_bring_isds`, `legacy_window_allows_before_sunset`, `annex14E_privileged_sectors_iff` |
| `Usmca/Chapter19_DigitalTrade.lean` | Chapter 19 (Digital Trade: Arts. 19.3, 19.11, 19.12, 19.16) | 8 | `compliant_iff_no_violations`, `nonzero_duty_violates_art19_3`, `unjustified_data_block_violates_art19_11`, `public_policy_exception_saves_art19_11`, `forced_localization_strict_violation`, `unjustified_source_code_mandate_violates_art19_16`, `judicial_remediation_saves_art19_16`, `violation_count_upper_bound` |
| `Usmca/Chapter23_RapidResponseLabor.lean` | Annexes 31-A & 31-B (Facility-Specific Rapid Response Labor Mechanism — RRM; linked to Annex 23-A) | 10 | `timely_remediation_blocks_suspension`, `non_covered_facility_immune`, `no_denial_of_rights_no_remedy`, `first_offense_tariff_or_penalty_only`, `second_offense_still_no_border_block`, `repeat_offense_unlocks_border_block`, `border_block_iff_repeat_unremediated`, `remedy_severity_monotone_in_priors`, `late_review_escalates_to_panel`, `statutory_rrm_timeline_exact` |
| `Usmca/Chapter31_DisputeSettlement.lean` | Chapter 31 (State-to-State Dispute Settlement: Art. 31.6.1 floors, 3-or-5 panels, Art. 31.19 unilateral suspension + panel review) | 10 | `retaliation_bounded_by_harm`, `retaliation_bounded_by_proposal`, `retaliation_zero_if_compliant`, `retaliation_zero_if_no_breach`, `retaliation_zero_if_invalid_panel`, `proposed_within_harm_fully_authorized`, `excessive_retaliation_capped_at_harm`, `unilateral_suspension_without_panel_review`, `statutory_consultation_floor_and_panel_cap`, `perishable_goods_consultation_floor_30` |
| `Usmca/Chapter34_Review2026.lean` | Chapter 34, Art. 34.7 (2026 Joint Review & 16-Year Sunset Clause) | 8 | `unanimous_2026_extends_to_2042`, `single_dissent_2026_locks_annual_review`, `terminated_is_absorbing`, `annual_review_without_unanimity_reaches_sunset`, `no_unanimity_2026_to_2035_guarantees_2036_termination`, `late_unanimity_rescues_before_sunset` |

## Kernel TCB Audit (`#print axioms`)

Running `lake env lean Usmca/VerifyAxioms.lean` produces the following verbatim Lean 4.36.0 kernel output — **zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms**:

```text
'Usmca.Chapter4.preferential_zero_tariff_iff' depends on axioms: [propext, Quot.sound]
'Usmca.Chapter4.classification_cliff_42_lvc' does not depend on any axioms
'Usmca.Chapter14.us_canada_post_legacy_isds_eliminated' depends on axioms: [propext, Quot.sound]
'Usmca.Chapter14.annex14E_bypasses_30_month_exhaustion' depends on axioms: [propext, Quot.sound]
'Usmca.Chapter19.compliant_iff_no_violations' depends on axioms: [propext]
'Usmca.Chapter19.forced_localization_strict_violation' depends on axioms: [propext]
'Usmca.Chapter23.timely_remediation_blocks_suspension' depends on axioms: [propext]
'Usmca.Chapter23.border_block_iff_repeat_unremediated' depends on axioms: [propext]
'Usmca.Chapter31.retaliation_bounded_by_harm' depends on axioms: [propext]
'Usmca.Chapter31.excessive_retaliation_capped_at_harm' depends on axioms: [propext, Quot.sound]
'Usmca.Chapter34.unanimous_2026_extends_to_2042' depends on axioms: [propext]
'Usmca.Chapter34.no_unanimity_2026_to_2035_guarantees_2036_termination' depends on axioms: [propext, Quot.sound]
```

## Verify Locally

```bash
lake clean && lake build
lake env lean Usmca/VerifyAxioms.lean
```

## License

MIT License. Copyright (c) 2026 santiberis.
