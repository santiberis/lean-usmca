/-!
# USMCA Chapter 23 & Annex 31-A: Facility-Specific Rapid Response Labor Mechanism (RRM)

Formalizes the United States–Mexico Facility-Specific Rapid Response Labor
Mechanism under USMCA / T-MEC Chapter 23 (Labor) and Annex 31-A:
  - Covered Facilities: Mexican facilities in a Priority Sector (manufactured goods,
    services, or mining) that produce goods or supply services traded between the
    Parties or competing in the other Party's territory (Art. 31-A.15).
  - Denial of Rights: violation of the right of free association or collective
    bargaining under Mexico's Annex 23-A labor legislation (Art. 31-A.2).
  - 45-Day Mexico Review Window: Mexico has 45 days from a review request to
    conduct its domestic review and report findings (Art. 31-A.4.2).
  - Timely Remediation Plan: an agreed remediation plan completed within the
    statutory window strictly blocks tariff suspension and all RRM remedies
    (Art. 31-A.4.5, Art. 31-A.8).
  - 85-Day Independent Panel Determination: if unresolved, an independent RRM
    panel verifies and determines whether a Denial of Rights exists within 85 days
    (30 days verification + 30 days determination + 25 days procedural buffer).
  - Tiered Remedies (Art. 31-A.10):
      * 1st offense (`priorDenials = 0`): suspension of preferential tariff treatment
      * 2nd offense (`priorDenials = 1`): suspension of tariff preference + monetary penalties
      * 3rd / repeat offense (`priorDenials ≥ 2`): block entry of goods at the border!

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace Usmca.Chapter23

/-- Priority sector classification under Annex 31-A, Article 31-A.15. -/
inductive PrioritySector where
  | manufacturedGoods
  | services
  | mining
  | nonPriority
  deriving DecidableEq, Repr

/-- Tiered enforcement remedies under Annex 31-A, Article 31-A.10. -/
inductive RrmRemedy where
  | none
  | suspendPreferentialTariff
  | suspendTariffAndPenalties
  | blockEntryOfGoods
  deriving DecidableEq, Repr

/-- Statutory 45-day window for Mexico's domestic review (Art. 31-A.4.2). -/
def mexicoReviewWindowDays : Nat := 45

/-- Statutory 85-day window for independent RRM panel verification & determination. -/
def panelDeterminationWindowDays : Nat := 85

/-- Maximum combined review + panel determination timeline (45 + 85 = 130 days). -/
def maxTotalRrmTimelineDays : Nat := mexicoReviewWindowDays + panelDeterminationWindowDays

/-- An Annex 31-A Rapid Response Labor Mechanism enforcement case. -/
structure RrmCase where
  /-- Whether the facility is located in Mexico (Annex 31-A territorial scope). -/
  locatedInMexico              : Bool
  /-- Economic sector of the facility (Art. 31-A.15 Priority Sector). -/
  sector                       : PrioritySector
  /-- Whether freedom of association rights are denied at the facility. -/
  violatesFreedomOfAssociation : Bool
  /-- Whether collective bargaining rights are denied at the facility. -/
  violatesCollectiveBargaining : Bool
  /-- Elapsed days for Mexico's domestic review (statutory ceiling: 45 days). -/
  mexicoReviewDays             : Nat
  /-- Whether Mexico and the U.S. agreed on a course of remediation. -/
  remediationAgreed            : Bool
  /-- Whether the agreed remediation plan was completed on time. -/
  remediationCompletedTimely   : Bool
  /-- Whether the independent RRM panel determined a Denial of Rights exists. -/
  panelDeterminesDenial        : Bool
  /-- Number of prior Denial of Rights determinations at the same facility / owner. -/
  priorDenials                 : Nat
  deriving DecidableEq, Repr

/-- Whether a facility is a Covered Facility in a Priority Sector under Art. 31-A.15. -/
def isCoveredFacility (c : RrmCase) : Prop :=
  c.locatedInMexico = true ∧ c.sector ≠ .nonPriority

instance (c : RrmCase) : Decidable (isCoveredFacility c) := by
  unfold isCoveredFacility
  infer_instance

/-- Denial of Rights predicate under Art. 31-A.2 (freedom of association or
    collective bargaining violation). -/
def hasDenialOfRights (c : RrmCase) : Prop :=
  c.violatesFreedomOfAssociation = true ∨ c.violatesCollectiveBargaining = true

instance (c : RrmCase) : Decidable (hasDenialOfRights c) := by
  unfold hasDenialOfRights
  infer_instance

/-- Timely completed remediation within Mexico's 45-day review window. -/
def timelyRemediated (c : RrmCase) : Prop :=
  c.remediationAgreed = true ∧
  c.remediationCompletedTimely = true ∧
  c.mexicoReviewDays ≤ mexicoReviewWindowDays

instance (c : RrmCase) : Decidable (timelyRemediated c) := by
  unfold timelyRemediated
  infer_instance

/-- Whether the case escalates past Mexico's 45-day review to an independent panel. -/
def escalatesToPanel (c : RrmCase) : Prop :=
  isCoveredFacility c ∧ hasDenialOfRights c ∧ ¬ timelyRemediated c

instance (c : RrmCase) : Decidable (escalatesToPanel c) := by
  unfold escalatesToPanel
  infer_instance

/-- Whether an RRM enforcement remedy is legally authorized under Art. 31-A.10. -/
def remedyAuthorized (c : RrmCase) : Prop :=
  escalatesToPanel c ∧ c.panelDeterminesDenial = true

instance (c : RrmCase) : Decidable (remedyAuthorized c) := by
  unfold remedyAuthorized
  infer_instance

/-- Computable tiered RRM remedy selector (Art. 31-A.10.2). -/
def rrmRemedy (c : RrmCase) : RrmRemedy :=
  if remedyAuthorized c then
    match c.priorDenials with
    | 0 => .suspendPreferentialTariff
    | 1 => .suspendTariffAndPenalties
    | _ => .blockEntryOfGoods
  else
    .none

/-- Ordinal severity rank of an RRM remedy (0 = none, 3 = full border block). -/
def remedySeverity : RrmRemedy → Nat
  | .none                      => 0
  | .suspendPreferentialTariff => 1
  | .suspendTariffAndPenalties => 2
  | .blockEntryOfGoods         => 3

/-- Theorem 1: Timely completed remediation within the 45-day review window
    strictly blocks tariff suspension and every other RRM remedy, regardless of
    prior history or panel posture. -/
theorem timely_remediation_blocks_suspension (c : RrmCase)
    (hRem : timelyRemediated c) :
    rrmRemedy c = .none := by
  unfold rrmRemedy
  have hNotAuth : ¬ remedyAuthorized c := by
    intro hAuth
    exact hAuth.1.2.2 hRem
  simp [hNotAuth]

/-- Theorem 2: Non-covered facilities (outside Mexico or non-priority sector)
    cannot be sanctioned under Annex 31-A. -/
theorem non_covered_facility_immune (c : RrmCase)
    (hNotCov : ¬ isCoveredFacility c) :
    rrmRemedy c = .none := by
  unfold rrmRemedy
  have hNotAuth : ¬ remedyAuthorized c := by
    intro hAuth
    exact hNotCov hAuth.1.1
  simp [hNotAuth]

/-- Theorem 3: Without a Denial of Rights (both freedom of association and
    collective bargaining respected), no RRM remedy can be imposed. -/
theorem no_denial_of_rights_no_remedy (c : RrmCase)
    (hFoa : c.violatesFreedomOfAssociation = false)
    (hCb : c.violatesCollectiveBargaining = false) :
    rrmRemedy c = .none := by
  unfold rrmRemedy
  have hNotAuth : ¬ remedyAuthorized c := by
    intro hAuth
    have hDen := hAuth.1.2.1
    unfold hasDenialOfRights at hDen
    simp [hFoa, hCb] at hDen
  simp [hNotAuth]

/-- Theorem 4: First un-remediated Denial of Rights (`priorDenials = 0`) triggers
    suspension of preferential tariff treatment only (not border blocking). -/
theorem first_offense_suspends_tariff_only (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hFirst : c.priorDenials = 0) :
    rrmRemedy c = .suspendPreferentialTariff ∧ rrmRemedy c ≠ .blockEntryOfGoods := by
  unfold rrmRemedy
  simp [hAuth, hFirst]

/-- Theorem 5: Second un-remediated Denial of Rights (`priorDenials = 1`) escalates
    to suspension of preferential tariffs plus monetary penalties. -/
theorem second_offense_adds_penalties (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hSecond : c.priorDenials = 1) :
    rrmRemedy c = .suspendTariffAndPenalties := by
  unfold rrmRemedy
  simp [hAuth, hSecond]

/-- Theorem 6: Repeat offenses (`priorDenials ≥ 2`, i.e., 3rd or subsequent
    Denial of Rights) unlock full blocking of entry of goods at the border. -/
theorem repeat_offense_unlocks_border_block (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hRepeat : c.priorDenials ≥ 2) :
    rrmRemedy c = .blockEntryOfGoods := by
  unfold rrmRemedy
  simp only [hAuth, ↓reduceIte]
  cases hP : c.priorDenials with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ m => rfl

/-- Theorem 7: Exact iff characterization of border-entry blocking under Annex 31-A. -/
theorem border_block_iff_repeat_unremediated (c : RrmCase) :
    rrmRemedy c = .blockEntryOfGoods ↔
      (remedyAuthorized c ∧ c.priorDenials ≥ 2) := by
  constructor
  · intro hBlock
    unfold rrmRemedy at hBlock
    by_cases hAuth : remedyAuthorized c
    · simp only [hAuth, ↓reduceIte] at hBlock
      cases hP : c.priorDenials with
      | zero => simp [hP] at hBlock
      | succ n =>
          cases n with
          | zero => simp [hP] at hBlock
          | succ m => exact ⟨hAuth, by omega⟩
    · simp [hAuth] at hBlock
  · rintro ⟨hAuth, hRep⟩
    exact repeat_offense_unlocks_border_block c hAuth hRep

/-- Theorem 8: Remedy severity is monotonically non-decreasing in the number of
    prior Denial of Rights determinations. -/
theorem remedy_severity_monotone_in_priors (c : RrmCase) :
    remedySeverity (rrmRemedy c) ≤
      remedySeverity (rrmRemedy { c with priorDenials := c.priorDenials + 1 }) := by
  have hSameAuth : remedyAuthorized { c with priorDenials := c.priorDenials + 1 } ↔ remedyAuthorized c := by
    unfold remedyAuthorized escalatesToPanel isCoveredFacility hasDenialOfRights timelyRemediated
    rfl
  unfold rrmRemedy
  by_cases hAuth : remedyAuthorized c
  · have hAuth' : remedyAuthorized { c with priorDenials := c.priorDenials + 1 } := hSameAuth.mpr hAuth
    simp only [hAuth, hAuth', ↓reduceIte]
    cases c.priorDenials with
    | zero => decide
    | succ n =>
        cases n with
        | zero => decide
        | succ m => exact Nat.le_refl 3
  · have hNotAuth' : ¬ remedyAuthorized { c with priorDenials := c.priorDenials + 1 } := by
      intro h
      exact hAuth (hSameAuth.mp h)
    simp [hAuth, hNotAuth']

/-- Theorem 9: Exceeding Mexico's 45-day review window defeats timely remediation
    and escalates a covered Denial of Rights case to an independent RRM panel. -/
theorem late_review_escalates_to_panel (c : RrmCase)
    (hCov : isCoveredFacility c)
    (hDen : hasDenialOfRights c)
    (hLate : c.mexicoReviewDays > mexicoReviewWindowDays) :
    escalatesToPanel c := by
  refine ⟨hCov, hDen, ?_⟩
  intro hRem
  have hDays := hRem.2.2
  omega

/-- Theorem 10: Statutory RRM timeline ceiling is exactly 130 days
    (45-day Mexico review + 85-day independent panel determination). -/
theorem statutory_rrm_timeline_exact :
    mexicoReviewWindowDays = 45 ∧
    panelDeterminationWindowDays = 85 ∧
    maxTotalRrmTimelineDays = 130 := by
  decide

end Usmca.Chapter23
