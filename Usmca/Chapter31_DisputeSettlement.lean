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
  - Art. 31.19.1: 45-Day Minimum Compliance Window after receipt of the final report
    (floor, NOT a ceiling — Parties may agree to a longer period)
  - Art. 31.19.1–3: Suspension of benefits of equivalent effect by the complaining Party
    (`retaliationValueUSD ≤ nullificationImpairmentUSD`, with or without reconvened-panel review).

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

/-- Statutory minimum compliance wait floor in days after final report (Art. 31.19.1):
    a floor (≥ 45 days before suspension may begin), NOT a ceiling. -/
def minComplianceWindowDays : Nat := 45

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
  /-- Days elapsed in the compliance window after final report (Art. 31.19.1: ≥ 45 floor). -/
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

/-- Panel report phase elapsed days (Art. 31.17.1 initial ≤ 150 + Art. 31.17.5 final ≤ 30). -/
def panelReportDays (d : StateDispute) : Nat :=
  d.initialReportDays + d.finalReportDays

/-- Post-consultation panel + compliance elapsed days (Art. 31.17–31.19). -/
def panelPhaseDays (d : StateDispute) : Nat :=
  panelReportDays d + d.complianceWindowDays

/-- Total elapsed dispute days from consultation request through compliance window. -/
def totalDisputeDays (d : StateDispute) : Nat :=
  d.consultationDays + panelPhaseDays d

/-- Procedural validity of the Chapter 31 statutory timetable:
    - Consultation meets the Art. 31.6.1 minimum wait floor (30d perishable / 75d general)
    - Initial report ≤ 150d (Art. 31.17.1), final report ≤ 30d (Art. 31.17.5)
    - Compliance window meets the Art. 31.19.1 minimum wait floor (≥ 45d). -/
def respectsStatutoryTimeline (d : StateDispute) : Prop :=
  minConsultationWaitDays d.goodsCategory ≤ d.consultationDays ∧
  d.initialReportDays ≤ maxInitialReportDays ∧
  d.finalReportDays ≤ maxFinalReportDays ∧
  minComplianceWindowDays ≤ d.complianceWindowDays

instance (d : StateDispute) : Decidable (respectsStatutoryTimeline d) := by
  unfold respectsStatutoryTimeline
  infer_instance

/-- Whether suspension of benefits (retaliation) is legally unlocked under Art. 31.19.1:
    valid panel size (3 or 5), breach found, 45-day minimum compliance window elapsed,
    and responding Party did not comply. -/
def retaliationUnlocked (d : StateDispute) : Prop :=
  validPanelSize d.panelMembers ∧
  d.panelFoundBreach = true ∧
  minComplianceWindowDays ≤ d.complianceWindowDays ∧
  d.compliedWithin45Days = false

instance (d : StateDispute) : Decidable (retaliationUnlocked d) := by
  unfold retaliationUnlocked
  infer_instance

/-- Authorized retaliation in USD under Art. 31.19.1–3:
    - 0 if retaliation is not unlocked (including before the 45-day compliance floor).
    - When unlocked, Art. 31.19.1 authorizes suspending only "benefits of equivalent effect",
      so authorized retaliation is ALWAYS capped at `min proposedRetaliationUSD nullificationImpairmentUSD`
      regardless of whether reconvened-panel review (Art. 31.19.3) is requested. -/
def authorizedRetaliationUSD (d : StateDispute) : Nat :=
  if retaliationUnlocked d then
    Nat.min d.proposedRetaliationUSD d.nullificationImpairmentUSD
  else
    0

/-- Theorem 1 (Equivalent-Effect Proportionality Bound under Art. 31.19.1–3):
    Authorized retaliation NEVER exceeds quantified nullification or impairment,
    with or without panel review. -/
theorem retaliation_bounded_by_harm (d : StateDispute) :
    authorizedRetaliationUSD d ≤ d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  by_cases h : retaliationUnlocked d
  · simp only [h, ↓reduceIte]
    exact Nat.min_le_right d.proposedRetaliationUSD d.nullificationImpairmentUSD
  · simp [h]

/-- Theorem 2: Authorized retaliation never exceeds the complaining Party's proposal. -/
theorem retaliation_bounded_by_proposal (d : StateDispute) :
    authorizedRetaliationUSD d ≤ d.proposedRetaliationUSD := by
  unfold authorizedRetaliationUSD
  by_cases h : retaliationUnlocked d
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
    have hF := hU.2.2.2
    simp [hComp] at hF
  simp [hNot]

/-- Theorem 3b: Premature retaliation before the 45-day compliance floor elapses
    (Art. 31.19.1) is strictly barred (`authorizedRetaliationUSD d = 0`). -/
theorem retaliation_zero_before_45_day_floor (d : StateDispute)
    (hPremature : d.complianceWindowDays < minComplianceWindowDays) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    have hGe := hU.2.2.1
    omega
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
  simp only [hUnl, ↓reduceIte, Nat.min_def]
  split <;> omega

/-- Theorem 7: When retaliation is unlocked and the proposal exceeds quantified harm,
    authorized retaliation is capped strictly at `nullificationImpairmentUSD`
    (equivalent effect under Art. 31.19.1–3). -/
theorem excessive_retaliation_capped_at_harm (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hGt : d.proposedRetaliationUSD > d.nullificationImpairmentUSD) :
    authorizedRetaliationUSD d = d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  simp only [hUnl, ↓reduceIte, Nat.min_def]
  split <;> omega

/-- Theorem 8 (Unilateral Suspension under Art. 31.19.1): Even when the responding Party
    does not request panel review, Art. 31.19.1 limits suspension to "benefits of equivalent
    effect", capping authorization at `nullificationImpairmentUSD`. -/
theorem unilateral_suspension_without_panel_review (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (_hNoRev : d.panelReviewRequested = false) :
    authorizedRetaliationUSD d ≤ d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  simp only [hUnl, ↓reduceIte]
  exact Nat.min_le_right d.proposedRetaliationUSD d.nullificationImpairmentUSD

/-- Theorem 9 (Statutory Wait Floors & Panel Report Cap): Every procedurally valid
    Chapter 31 dispute satisfies BOTH wait floors (Art. 31.6.1 consultation floor of
    30d perishable / 75d general + Art. 31.19.1 compliance floor of 45d) and caps the
    panel report phase at 180 days (150 + 30), without inventing upper caps on
    consultations or compliance windows. -/
theorem statutory_consultation_floor_and_panel_cap (d : StateDispute)
    (hValid : respectsStatutoryTimeline d) :
    minConsultationWaitDays d.goodsCategory + minComplianceWindowDays ≤ totalDisputeDays d ∧
    panelReportDays d ≤ 180 := by
  unfold respectsStatutoryTimeline maxInitialReportDays maxFinalReportDays
    minComplianceWindowDays at hValid
  unfold totalDisputeDays panelPhaseDays panelReportDays minComplianceWindowDays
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
