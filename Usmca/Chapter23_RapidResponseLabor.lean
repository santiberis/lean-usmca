/-!
# USMCA Annexes 31-A & 31-B: Facility-Specific Rapid Response Labor Mechanism (RRM)

Formalizes the Facility-Specific Rapid Response Labor Mechanism under
USMCA / T-MEC **Annex 31-A** (United States–Mexico, with parallel **Annex 31-B**
for Canada–Mexico), enforcing freedom of association and collective bargaining
rights linked to Mexico's Annex 23-A labor legislation:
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
  - 30-Day Post-Verification Panel Determination Window (Art. 31-A.8): after
    conducting its verification, the independent RRM panel has 30 days to make
    its determination of whether a Denial of Rights exists.
  - Remedies (Art. 31-A.10.2):
      * 1st & 2nd determinations (`priorDenials < 2`): suspension of preferential
        tariff treatment OR imposition of monetary penalties (both available from
        the first determination under Art. 31-A.10.2)
      * Repeat offense (`priorDenials ≥ 2`, i.e., after 2 prior determinations):
        denial of entry of goods at the border!

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace Usmca.Chapter23

/-- Priority sector classification under Annex 31-A, Article 31-A.15 (parallel Annex 31-B). -/
inductive PrioritySector where
  | manufacturedGoods
  | services
  | mining
  | nonPriority
  deriving DecidableEq, Repr

/-- Tiered enforcement remedies under Annex 31-A, Article 31-A.10.2:
    - `tariffSuspensionOrMonetaryPenalty`: available from the 1st determination
    - `blockEntryOfGoods`: denial of entry requires at least 2 prior determinations. -/
inductive RrmRemedy where
  | none
  | tariffSuspensionOrMonetaryPenalty
  | blockEntryOfGoods
  deriving DecidableEq, Repr

/-- Statutory 45-day window for Mexico's domestic review (Art. 31-A.4.2). -/
def mexicoReviewWindowDays : Nat := 45

/-- Statutory 30-day post-verification panel determination window (Art. 31-A.8). -/
def panelPostVerificationWindowDays : Nat := 30

/-- Combined statutory domestic review + post-verification panel determination windows (45 + 30 = 75 days). -/
def coreReviewAndDeterminationDays : Nat := mexicoReviewWindowDays + panelPostVerificationWindowDays

/-- An Annex 31-A / 31-B Rapid Response Labor Mechanism enforcement case. -/
structure RrmCase where
  /-- Whether the facility is located in Mexico (Annex 31-A / 31-B territorial scope). -/
  locatedInMexico              : Bool
  /-- Economic sector of the facility (Art. 31-A.15 Priority Sector). -/
  sector                       : PrioritySector
  /-- Whether freedom of association rights are denied at the facility. -/
  violatesFreedomOfAssociation : Bool
  /-- Whether collective bargaining rights are denied at the facility. -/
  violatesCollectiveBargaining : Bool
  /-- Elapsed days for Mexico's domestic review (statutory ceiling: 45 days). -/
  mexicoReviewDays             : Nat
  /-- Whether the Parties agreed on a course of remediation. -/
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

/-- Computable RRM remedy selector per Art. 31-A.10.2:
    - First or second determination (`priorDenials < 2`): tariff suspension or monetary penalties.
    - Third or subsequent determination (`priorDenials ≥ 2`): denial of entry of goods. -/
def rrmRemedy (c : RrmCase) : RrmRemedy :=
  if remedyAuthorized c then
    if c.priorDenials ≥ 2 then .blockEntryOfGoods
    else .tariffSuspensionOrMonetaryPenalty
  else
    .none

/-- Ordinal severity rank of an RRM remedy (0 = none, 1 = tariff/penalty, 2 = border block). -/
def remedySeverity : RrmRemedy → Nat
  | .none                              => 0
  | .tariffSuspensionOrMonetaryPenalty => 1
  | .blockEntryOfGoods                 => 2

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
    cannot be sanctioned under Annex 31-A / 31-B. -/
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

/-- Theorem 4: First un-remediated Denial of Rights (`priorDenials = 0`) authorizes
    tariff suspension or monetary penalties (Art. 31-A.10.2), NOT denial of entry. -/
theorem first_offense_tariff_or_penalty_only (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hFirst : c.priorDenials = 0) :
    rrmRemedy c = .tariffSuspensionOrMonetaryPenalty ∧ rrmRemedy c ≠ .blockEntryOfGoods := by
  unfold rrmRemedy
  simp [hAuth, hFirst]

/-- Theorem 5: Second un-remediated Denial of Rights (`priorDenials = 1`) still
    authorizes tariff suspension or monetary penalties without unlocking border blocking. -/
theorem second_offense_still_no_border_block (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hSecond : c.priorDenials = 1) :
    rrmRemedy c = .tariffSuspensionOrMonetaryPenalty ∧ rrmRemedy c ≠ .blockEntryOfGoods := by
  unfold rrmRemedy
  simp [hAuth, hSecond]

/-- Theorem 6: Repeat offenses (`priorDenials ≥ 2`, i.e., 2 prior determinations)
    unlock denial of entry of goods at the border under Art. 31-A.10.2. -/
theorem repeat_offense_unlocks_border_block (c : RrmCase)
    (hAuth : remedyAuthorized c)
    (hRepeat : c.priorDenials ≥ 2) :
    rrmRemedy c = .blockEntryOfGoods := by
  unfold rrmRemedy
  simp [hAuth, hRepeat]

/-- Theorem 7: Exact iff characterization of border-entry blocking under Annex 31-A / 31-B. -/
theorem border_block_iff_repeat_unremediated (c : RrmCase) :
    rrmRemedy c = .blockEntryOfGoods ↔
      (remedyAuthorized c ∧ c.priorDenials ≥ 2) := by
  constructor
  · intro hBlock
    unfold rrmRemedy at hBlock
    by_cases hAuth : remedyAuthorized c
    · simp only [hAuth, ↓reduceIte] at hBlock
      by_cases hRep : c.priorDenials ≥ 2
      · exact ⟨hAuth, hRep⟩
      · simp [hRep] at hBlock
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
    by_cases h2 : c.priorDenials ≥ 2
    · have h2' : c.priorDenials + 1 ≥ 2 := by omega
      simp [h2, h2']
    · by_cases h2' : c.priorDenials + 1 ≥ 2
      · simp [h2, h2', remedySeverity]
      · simp [h2, h2']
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

/-- Theorem 10: Statutory RRM core windows are 45 days (Mexico domestic review, Art. 31-A.4.2)
    and 30 days (post-verification panel determination, Art. 31-A.8), totaling 75 days. -/
theorem statutory_rrm_timeline_exact :
    mexicoReviewWindowDays = 45 ∧
    panelPostVerificationWindowDays = 30 ∧
    coreReviewAndDeterminationDays = 75 := by
  decide

end Usmca.Chapter23
