/-!
# USMCA Chapter 31: State-to-State Dispute Settlement & Retaliation Math

Formalizes the USMCA / T-MEC Chapter 31 State-to-State Dispute Settlement
mechanism and equivalent-effect retaliation bounds:
  - Art. 31.4: Mandatory Consultations (30 days for perishable goods; 75 days general)
  - Art. 31.9: 5-Member Dispute Settlement Panel formation (strictly 5 panelists)
  - Art. 31.17.1: Initial Panel Report within 150 days of last panelist appointment
  - Art. 31.17.5: Final Panel Report within 30 days of initial report
  - Art. 31.19.1: 45-Day Compliance Window after receipt of the final report
  - Art. 31.19.1–3: Suspension of Benefits ("Equivalent Effect" Retaliation) strictly
    bounded by the level of nullification or impairment (`retaliationValueUSD ≤ nullificationImpairmentUSD`).

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace Usmca.Chapter31

/-- Goods category governing the statutory Art. 31.4 consultation window. -/
inductive GoodsCategory where
  | perishable
  | general
  deriving DecidableEq, Repr

/-- Statutory consultation ceiling in days (Art. 31.4.8):
    30 days for perishable goods, 75 days for general disputes. -/
def maxConsultationDays : GoodsCategory → Nat
  | .perishable => 30
  | .general    => 75

/-- Statutory panel size under Art. 31.9 (5-member panel). -/
def requiredPanelMembers : Nat := 5

/-- Statutory initial report deadline in days (Art. 31.17.1). -/
def maxInitialReportDays : Nat := 150

/-- Statutory final report deadline in days after initial report (Art. 31.17.5). -/
def maxFinalReportDays : Nat := 30

/-- Statutory compliance window in days after final report (Art. 31.19.1). -/
def maxComplianceWindowDays : Nat := 45

/-- A Chapter 31 State-to-State dispute record. -/
structure StateDispute where
  goodsCategory              : GoodsCategory
  /-- Consultation period elapsed in days (Art. 31.4). -/
  consultationDays           : Nat
  /-- Number of panelists seated on the Chapter 31 panel (Art. 31.9: must be 5). -/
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
  /-- Quantified trade harm (nullification or impairment) in USD. -/
  nullificationImpairmentUSD : Nat
  /-- Retaliatory tariff suspension proposed by the complaining Party in USD. -/
  proposedRetaliationUSD     : Nat
  deriving DecidableEq, Repr

/-- Total elapsed dispute days from consultation request through compliance window. -/
def totalDisputeDays (d : StateDispute) : Nat :=
  d.consultationDays + d.initialReportDays + d.finalReportDays + d.complianceWindowDays

/-- Procedural validity of the Chapter 31 statutory timetable. -/
def respectsStatutoryTimeline (d : StateDispute) : Prop :=
  30 ≤ d.consultationDays ∧
  d.consultationDays ≤ maxConsultationDays d.goodsCategory ∧
  d.initialReportDays ≤ maxInitialReportDays ∧
  d.finalReportDays ≤ maxFinalReportDays ∧
  d.complianceWindowDays ≤ maxComplianceWindowDays

instance (d : StateDispute) : Decidable (respectsStatutoryTimeline d) := by
  unfold respectsStatutoryTimeline
  infer_instance

/-- Whether suspension of benefits (retaliation) is legally unlocked under Art. 31.19. -/
def retaliationUnlocked (d : StateDispute) : Prop :=
  d.panelMembers = requiredPanelMembers ∧
  d.panelFoundBreach = true ∧
  d.compliedWithin45Days = false

instance (d : StateDispute) : Decidable (retaliationUnlocked d) := by
  unfold retaliationUnlocked
  infer_instance

/-- Authorized retaliation in USD under Art. 31.19 equivalent-effect cap:
    0 if retaliation is not unlocked; otherwise `min proposedRetaliationUSD nullificationImpairmentUSD`. -/
def authorizedRetaliationUSD (d : StateDispute) : Nat :=
  if retaliationUnlocked d then
    Nat.min d.proposedRetaliationUSD d.nullificationImpairmentUSD
  else
    0

/-- Theorem 1 (Proportionality Bound): Authorized retaliation under Chapter 31
    NEVER exceeds the quantified level of nullification or impairment. -/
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
    have hF := hU.2.2
    simp [hComp] at hF
  simp [hNot]

/-- Theorem 4: If the 5-member panel finds no breach, retaliation is strictly 0. -/
theorem retaliation_zero_if_no_breach (d : StateDispute)
    (hNoBreach : d.panelFoundBreach = false) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    have hB := hU.2.1
    simp [hNoBreach] at hB
  simp [hNot]

/-- Theorem 5: A panel that does not have exactly 5 members (Art. 31.9) cannot
    authorize retaliatory suspension of benefits. -/
theorem retaliation_zero_if_invalid_panel (d : StateDispute)
    (hBadPanel : d.panelMembers ≠ 5) :
    authorizedRetaliationUSD d = 0 := by
  unfold authorizedRetaliationUSD
  have hNot : ¬ retaliationUnlocked d := by
    intro hU
    exact hBadPanel hU.1
  simp [hNot]

/-- Theorem 6: When retaliation is unlocked and the proposed level is within the
    quantified harm, the full proposed retaliation is authorized. -/
theorem proposed_within_harm_fully_authorized (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hLe : d.proposedRetaliationUSD ≤ d.nullificationImpairmentUSD) :
    authorizedRetaliationUSD d = d.proposedRetaliationUSD := by
  unfold authorizedRetaliationUSD
  simp only [hUnl, ↓reduceIte, Nat.min_def]
  split <;> omega

/-- Theorem 7: When retaliation is unlocked and the proposal exceeds quantified
    harm, Art. 31.19 caps authorized retaliation strictly at `nullificationImpairmentUSD`. -/
theorem excessive_retaliation_capped_at_harm (d : StateDispute)
    (hUnl : retaliationUnlocked d)
    (hGt : d.proposedRetaliationUSD > d.nullificationImpairmentUSD) :
    authorizedRetaliationUSD d = d.nullificationImpairmentUSD := by
  unfold authorizedRetaliationUSD
  simp only [hUnl, ↓reduceIte, Nat.min_def]
  split <;> omega

/-- Theorem 8 (Total Dispute Timeline Bounds): Every procedurally valid Chapter 31
    dispute takes at least 30 days and at most 300 days (75 + 150 + 30 + 45). -/
theorem total_dispute_timeline_bounds (d : StateDispute)
    (hValid : respectsStatutoryTimeline d) :
    30 ≤ totalDisputeDays d ∧ totalDisputeDays d ≤ 300 := by
  unfold respectsStatutoryTimeline maxInitialReportDays maxFinalReportDays
    maxComplianceWindowDays at hValid
  unfold totalDisputeDays
  cases hCat : d.goodsCategory <;> simp [hCat, maxConsultationDays] at hValid <;> omega

/-- Theorem 9 (Perishable Goods Fast-Track Bound): For perishable goods disputes,
    the maximum statutory timeline is strictly capped at 255 days (30 + 150 + 30 + 45),
    45 days faster than the 300-day general ceiling. -/
theorem perishable_goods_max_timeline_255 (d : StateDispute)
    (hPerish : d.goodsCategory = .perishable)
    (hValid : respectsStatutoryTimeline d) :
    totalDisputeDays d ≤ 255 := by
  unfold respectsStatutoryTimeline maxInitialReportDays maxFinalReportDays
    maxComplianceWindowDays at hValid
  rw [hPerish] at hValid
  simp [maxConsultationDays] at hValid
  unfold totalDisputeDays
  omega

/-- Theorem 10: Exact iff characterization of positive authorized retaliation. -/
theorem authorized_retaliation_pos_iff (d : StateDispute) :
    authorizedRetaliationUSD d > 0 ↔
      (retaliationUnlocked d ∧ d.proposedRetaliationUSD > 0 ∧ d.nullificationImpairmentUSD > 0) := by
  unfold authorizedRetaliationUSD
  by_cases h : retaliationUnlocked d
  · simp only [h, ↓reduceIte, true_and, Nat.min_def]
    split <;> omega
  · simp [h]

end Usmca.Chapter31
