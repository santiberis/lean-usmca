/-!
# USMCA Chapter 31: State-to-State Dispute Settlement & Retaliation Math

Formalizes the USMCA / T-MEC Chapter 31 State-to-State Dispute Settlement
mechanism and equivalent-effect retaliation bounds:
  - Art. 31.6.1: Minimum consultation wait floor before requesting a panel
    (30 days for perishable goods; 75 days general — floors, NOT ceilings)
  - Art. 31.9.1(a): 5-member default panel, or 3-member panel if the disputing
    Parties agree (`panelMembers = 3 ∨ panelMembers = 5`)
  - Art. 31.17.1: Initial Panel Report within 150 days of last panelist appointment
  - Art. 31.17.5: Final Panel Report within 30 days of initial report
  - Art. 31.19.1: 45-Day Compliance Window after receipt of the final report
  - Art. 31.19.1–3: Unilateral suspension of benefits by the complaining Party
    with optional reconvened-panel review capping retaliation at equivalent effect
    (`retaliationValueUSD ≤ nullificationImpairmentUSD`).

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace Usmca.Chapter31

/-- Goods category governing the Art. 31.6.1 minimum consultation wait floor. -/
inductive GoodsCategory where
  | perishable
  | general
  deriving DecidableEq, Repr

/-- Minimum consultation wait floor in days before requesting a panel (Art. 31.6.1):
    30 days for perishable goods, 75 days for general disputes. -/
def minConsultationWaitDays : GoodsCategory → Nat
  | .perishable => 30
  | .general    => 75

/-- Valid Chapter 31 panel sizes under Art. 31.9.1(a): 5 panelists (default) or 3 (by agreement). -/
def validPanelSize (n : Nat) : Prop :=
  n = 3 ∨ n = 5

instance (n : Nat) : Decidable (validPanelSize n) := by
  unfold validPanelSize
  infer_instance

/-- Statutory initial report deadline in days (Art. 31.17.1). -/
def maxInitialReportDays : Nat := 150

/-- Statutory final report deadline in days after initial report (Art. 31.17.5). -/
def maxFinalReportDays : Nat := 30

/-- Statutory compliance window in days after final report (Art. 31.19.1). -/
def maxComplianceWindowDays : Nat := 45

/-- A Chapter 31 State-to-State dispute record. -/
structure StateDispute where
  goodsCategory              : GoodsCategory
  /-- Consultation period elapsed in days before panel request (Art. 31.6.1 floor). -/
  consultationDays           : Nat
  /-- Number of panelists seated on the Chapter 31 panel (Art. 31.9.1(a): 3 or 5). -/
  panelMembers               : Nat
  /-- Days from panel constitution to initial report (Art. 31.17.1: ≤ 150). -/
  initialReportDays          : Nat
  /-- Days from initial report to final report (Art. 31.17.5: ≤ 30). -/
  finalReportDays            : Nat
  /-- Days in the compliance window (Art. 31.19.1: ≤ 45). -/
  complianceWindowDays       : Nat
  /-- Whether the final panel report found a treaty breach / nullification. -/
  panelFoundBreach           : Bool
  /-- Whether the responding Party complied within the 45-day compliance window. -/
  compliedWithin45Days       : Bool
  /-- Whether the responding Party requested Art. 31.19.3 panel review of the retaliation level. -/
  panelReviewRequested       : Bool := true
  /-- Quantified trade harm (nullification or impairment) in USD. -/
  nullificationImpairmentUSD : Nat
  /-- Retaliatory tariff suspension proposed by the complaining Party in USD. -/
  proposedRetaliationUSD     : Nat
  deriving DecidableEq, Repr

/-- Post-consultation panel + compliance elapsed days (Art. 31.17–31.19). -/
def panelPhaseDays (d : StateDispute) : Nat :=
  d.initialReportDays + d.finalReportDays + d.complianceWindowDays

/-- Total elapsed dispute days from consultation request through compliance window. -/
def totalDisputeDays (d : StateDispute) : Nat :=
  d.consultationDays + panelPhaseDays d

/-- Procedural validity of the Chapter 31 statutory timetable:
    - Consultation meets the Art. 31.6.1 minimum wait floor (30d perishable / 75d general)
    - Initial report ≤ 150d, final report ≤ 30d, compliance window ≤ 45d. -/
def respectsStatutoryTimeline (d : StateDispute) : Prop :=
  minConsultationWaitDays d.goodsCategory ≤ d.consultationDays ∧
  d.initialReportDays ≤ maxInitialReportDays ∧
  d.finalReportDays ≤ maxFinalReportDays ∧
  d.complianceWindowDays ≤ maxComplianceWindowDays

instance (d : StateDispute) : Decidable (respectsStatutoryTimeline d) := by
  unfold respectsStatutoryTimeline
  infer_instance

/-- Whether suspension of benefits (retaliation) is legally unlocked under Art. 31.19.1. -/
def retaliationUnlocked (d : StateDispute) : Prop :=
  validPanelSize d.panelMembers ∧
  d.panelFoundBreach = true ∧
  d.compliedWithin45Days = false

instance (d : StateDispute) : Decidable (retaliationUnlocked d) := by
  unfold retaliationUnlocked
  infer_instance

/-- Authorized retaliation in USD under Art. 31.19.1–3:
    - 0 if retaliation is not unlocked.
    - If panel review is requested (Art. 31.19.3), capped at `min proposedRetaliationUSD nullificationImpairmentUSD`.
    - If no panel review is requested (Art. 31.19.1), complaining Party may unilaterally suspend
      benefits at `proposedRetaliationUSD`. -/
def authorizedRetaliationUSD (d : StateDispute) : Nat :=
  if retaliationUnlocked d then
    if d.panelReviewRequested then
      Nat.min d.proposedRetaliationUSD d.nullificationImpairmentUSD
    else
      d.proposedRetaliationUSD
  else
    0

/-- Theorem 1 (Proportionality Bound under Art. 31.19.3 Panel Review): When panel review
    is invoked, authorized retaliation NEVER exceeds quantified nullification or impairment. -/
theorem retaliation_bounded_by_harm (d : StateDispute)
    (hRev : d.panelReviewRequested = true) :
    authorizedRetaliationUSD d ≤ d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  by_cases h : retaliationUnlocked d
  · simp only [h, hRev, ↓reduceIte]
    exact Nat.min_le_right d.proposedRetaliationUSD d.nullificationImpairmentUSD
  · simp [h]

/-- Theorem 2: Authorized retaliation never exceeds the complaining Party's proposal. -/
theorem retaliation_bounded_by_proposal (d : StateDispute) :
    authorizedRetaliationUSD d ≤ d.proposedRetaliationUSD := by
  unfold authorizedRetaliationUSD
  by_cases h : retaliationUnlocked d
  · cases d.panelReviewRequested
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Nat.min_le_left d.proposedRetaliationUSD d.nullificationImpairmentUSD
  · simp [h]

/-- Theorem 3: Timely compliance within the 45-day window strictly eliminates
    retaliation (`authorizedRetaliationUSD d = 0`). -/
theorem retaliation_zero_if_compliant (d : StateDispute)
    (hComp : d.compliedWithin45Days = true) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    have hF := hU.2.2
    simp [hComp] at hF
  simp [hNot]

/-- Theorem 4: If the panel finds no breach, retaliation is strictly 0. -/
theorem retaliation_zero_if_no_breach (d : StateDispute)
    (hNoBreach : d.panelFoundBreach = false) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    have hB := hU.2.1
    simp [hNoBreach] at hB
  simp [hNot]

/-- Theorem 5: A panel that has neither 3 nor 5 members (Art. 31.9.1(a)) cannot
    authorize retaliatory suspension of benefits. -/
theorem retaliation_zero_if_invalid_panel (d : StateDispute)
    (hBadPanel : d.panelMembers ≠ 3 ∧ d.panelMembers ≠ 5) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    rcases hU.1 with h3 | h5
    · exact hBadPanel.1 h3
    · exact hBadPanel.2 h5
  simp [hNot]

/-- Theorem 6: When retaliation is unlocked and the proposed level is within the
    quantified harm, the full proposed retaliation is authorized regardless of panel review. -/
theorem proposed_within_harm_fully_authorized (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hLe : d.proposedRetaliationUSD ≤ d.nullificationImpairmentUSD) :
    authorizedRetaliationUSD d = d.proposedRetaliationUSD := by
  unfold authorizedRetaliationUSD
  cases d.panelReviewRequested
  · simp [hUnl]
  · simp only [hUnl, ↓reduceIte, Nat.min_def]
    split <;> omega

/-- Theorem 7: When retaliation is unlocked, panel review is requested (Art. 31.19.3),
    and the proposal exceeds quantified harm, authorized retaliation is capped strictly
    at `nullificationImpairmentUSD`. -/
theorem excessive_retaliation_capped_at_harm (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hRev : d.panelReviewRequested = true)
    (hGt : d.proposedRetaliationUSD > d.nullificationImpairmentUSD) :
    authorizedRetaliationUSD d = d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  simp only [hUnl, hRev, ↓reduceIte, Nat.min_def]
  split <;> omega

/-- Theorem 8 (Unilateral Suspension under Art. 31.19.1): When retaliation is unlocked
    and the responding Party does not request panel review, the complaining Party may
    unilaterally suspend benefits at its proposed level. -/
theorem unilateral_suspension_without_panel_review (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hNoRev : d.panelReviewRequested = false) :
    authorizedRetaliationUSD d = d.proposedRetaliationUSD := by
  unfold authorizedRetaliationUSD
  simp [hUnl, hNoRev]

/-- Theorem 9 (Statutory Consultation Floor & Panel Phase Bound): Every procedurally
    valid Chapter 31 dispute satisfies the Art. 31.6.1 consultation wait floor
    (30d perishable / 75d general) and caps the post-consultation panel + compliance
    phases at 225 days (150 + 30 + 45), without inventing an upper cap on consultations. -/
theorem statutory_consultation_floor_and_panel_cap (d : StateDispute)
    (hValid : respectsStatutoryTimeline d) :
    minConsultationWaitDays d.goodsCategory ≤ totalDisputeDays d ∧
    panelPhaseDays d ≤ 225 := by
  unfold respectsStatutoryTimeline maxInitialReportDays maxFinalReportDays
    maxComplianceWindowDays at hValid
  unfold totalDisputeDays panelPhaseDays
  omega

/-- Theorem 10 (Perishable Goods Fast-Track Floor): Perishable goods disputes satisfy
    a 30-day consultation wait floor under Art. 31.6.1 — 45 days shorter than the
    75-day general floor. -/
theorem perishable_goods_consultation_floor_30 :
    minConsultationWaitDays .perishable = 30 ∧
    minConsultationWaitDays .general = 75 ∧
    minConsultationWaitDays .general - minConsultationWaitDays .perishable = 45 := by
  decide

end Usmca.Chapter31
