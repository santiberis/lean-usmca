/-!
# USMCA Chapter 19: Digital Trade Invariants

Formalizes core binding obligations of USMCA / T-MEC Chapter 19 (Digital Trade):
  - Art. 19.3: 0% customs duties on electronic transmissions (content transmitted electronically)
  - Art. 19.11: Cross-border transfer of information by electronic means
    (permitted restriction only under Art. 19.11.2 legitimate public policy exception)
  - Art. 19.12: Location of computing facilities (strict ban on forced server localization)
  - Art. 19.16: Source code (ban on forced disclosure of source code or algorithms,
    subject to Art. 19.16.2 regulatory/judicial remediation exception)

Proves soundness and completeness of a computable violation detector alongside
asymmetry theorems (e.g., Art. 19.12 admits no public-policy exception).
-/

namespace Usmca.Chapter19

/-- The three Parties to the USMCA / T-MEC. -/
inductive Party where
  | US
  | MX
  | CA
  deriving DecidableEq, Repr

/-- A domestic regulatory or fiscal measure affecting digital trade. -/
structure DigitalMeasure where
  enactingParty                    : Party
  /-- Customs duty imposed on electronic transmissions, in basis points (Art. 19.3). -/
  electronicTransmissionDutyBps    : Nat
  /-- Whether the measure restricts cross-border electronic data transfers (Art. 19.11). -/
  restrictsCrossBorderData         : Bool
  /-- Whether the measure satisfies the Art. 19.11.2 legitimate public policy exception
      (non-arbitrary, not a disguised restriction on trade, no greater than necessary). -/
  legitimatePublicPolicyException  : Bool
  /-- Whether the measure requires using or locating computing facilities in-territory (Art. 19.12). -/
  requiresLocalComputingFacilities : Bool
  /-- Whether the measure mandates transfer of or access to source code / algorithms (Art. 19.16). -/
  mandatesSourceCodeDisclosure     : Bool
  /-- Whether the disclosure is pursuant to Art. 19.16.2 (specific investigation,
      inspection, examination, enforcement action, or judicial proceeding). -/
  regulatoryOrJudicialRemediation  : Bool
  deriving DecidableEq, Repr

/-- Enumerated Chapter 19 treaty violations. -/
inductive Violation where
  | customsDutyOnElectronicTransmission
  | crossBorderDataRestriction
  | forcedServerLocalization
  | forcedSourceCodeDisclosure
  deriving DecidableEq, Repr

/-- Art. 19.3 compliance: no customs duties on electronic transmissions. -/
def art19_3_compliant (m : DigitalMeasure) : Prop :=
  m.electronicTransmissionDutyBps = 0

/-- Art. 19.11 compliance: no restriction on cross-border data transfers unless
    justified by a legitimate public policy exception (Art. 19.11.2). -/
def art19_11_compliant (m : DigitalMeasure) : Prop :=
  m.restrictsCrossBorderData = false ∨ m.legitimatePublicPolicyException = true

/-- Art. 19.12 compliance: strict prohibition on forced localization of computing facilities. -/
def art19_12_compliant (m : DigitalMeasure) : Prop :=
  m.requiresLocalComputingFacilities = false

/-- Art. 19.16 compliance: no forced source-code/algorithm disclosure unless
    pursuant to a specific regulatory or judicial proceeding (Art. 19.16.2). -/
def art19_16_compliant (m : DigitalMeasure) : Prop :=
  m.mandatesSourceCodeDisclosure = false ∨ m.regulatoryOrJudicialRemediation = true

/-- Overall Chapter 19 compliance across Arts. 19.3, 19.11, 19.12, and 19.16. -/
def chapter19Compliant (m : DigitalMeasure) : Prop :=
  art19_3_compliant m ∧
  art19_11_compliant m ∧
  art19_12_compliant m ∧
  art19_16_compliant m

/-- Computable Chapter 19 violation detector. -/
def detectViolations (m : DigitalMeasure) : List Violation :=
  (if m.electronicTransmissionDutyBps > 0 then [.customsDutyOnElectronicTransmission] else []) ++
  (if m.restrictsCrossBorderData && !m.legitimatePublicPolicyException then [.crossBorderDataRestriction] else []) ++
  (if m.requiresLocalComputingFacilities then [.forcedServerLocalization] else []) ++
  (if m.mandatesSourceCodeDisclosure && !m.regulatoryOrJudicialRemediation then [.forcedSourceCodeDisclosure] else [])

/-- Soundness & Completeness: a measure is Chapter 19 compliant if and only if
    `detectViolations` returns the empty list. -/
theorem compliant_iff_no_violations (m : DigitalMeasure) :
    chapter19Compliant m ↔ detectViolations m = [] := by
  unfold chapter19Compliant art19_3_compliant art19_11_compliant
    art19_12_compliant art19_16_compliant detectViolations
  cases hD : m.restrictsCrossBorderData <;>
  cases hP : m.legitimatePublicPolicyException <;>
  cases hL : m.requiresLocalComputingFacilities <;>
  cases hS : m.mandatesSourceCodeDisclosure <;>
  cases hR : m.regulatoryOrJudicialRemediation <;>
  by_cases hDuty : m.electronicTransmissionDutyBps = 0 <;>
  simp [hDuty] <;> omega

/-- Art. 19.3 Violation Theorem: any positive customs duty on electronic transmissions
    is detected as a violation and breaches Chapter 19. -/
theorem nonzero_duty_violates_art19_3 (m : DigitalMeasure)
    (hDuty : m.electronicTransmissionDutyBps > 0) :
    Violation.customsDutyOnElectronicTransmission ∈ detectViolations m ∧
    ¬ chapter19Compliant m := by
  constructor
  · unfold detectViolations
    simp [hDuty]
  · intro hComp
    have h0 := hComp.1
    unfold art19_3_compliant at h0
    omega

/-- Art. 19.11 Violation Theorem: restricting cross-border data transfers without
    a legitimate public policy exception breaches Chapter 19. -/
theorem unjustified_data_block_violates_art19_11 (m : DigitalMeasure)
    (hBlock : m.restrictsCrossBorderData = true)
    (hNoExc : m.legitimatePublicPolicyException = false) :
    Violation.crossBorderDataRestriction ∈ detectViolations m ∧
    ¬ chapter19Compliant m := by
  constructor
  · unfold detectViolations
    simp [hBlock, hNoExc]
  · intro hComp
    have h11 := hComp.2.1
    unfold art19_11_compliant at h11
    simp [hBlock, hNoExc] at h11

/-- Art. 19.11.2 Safe Harbor: a valid legitimate public policy exception satisfies Art. 19.11. -/
theorem public_policy_exception_saves_art19_11 (m : DigitalMeasure)
    (hExc : m.legitimatePublicPolicyException = true) :
    art19_11_compliant m := by
  exact Or.inr hExc

/-- Art. 19.12 Strict Ban Theorem: forced server localization violates Chapter 19
    even if the enacting Party invokes a legitimate public policy exception
    (reflecting the structural absence of a public-policy carve-out in Art. 19.12). -/
theorem forced_localization_strict_violation (m : DigitalMeasure)
    (hLoc : m.requiresLocalComputingFacilities = true) :
    Violation.forcedServerLocalization ∈ detectViolations m ∧
    ¬ chapter19Compliant m := by
  constructor
  · unfold detectViolations
    simp [hLoc]
  · intro hComp
    have h12 := hComp.2.2.1
    unfold art19_12_compliant at h12
    simp [hLoc] at h12

/-- Art. 19.16 Violation Theorem: mandating source code or algorithm disclosure
    outside a specific regulatory or judicial proceeding breaches Chapter 19. -/
theorem unjustified_source_code_mandate_violates_art19_16 (m : DigitalMeasure)
    (hSrc : m.mandatesSourceCodeDisclosure = true)
    (hNoRem : m.regulatoryOrJudicialRemediation = false) :
    Violation.forcedSourceCodeDisclosure ∈ detectViolations m ∧
    ¬ chapter19Compliant m := by
  constructor
  · unfold detectViolations
    simp [hSrc, hNoRem]
  · intro hComp
    have h16 := hComp.2.2.2
    unfold art19_16_compliant at h16
    simp [hSrc, hNoRem] at h16

/-- Art. 19.16.2 Safe Harbor: regulatory or judicial remediation satisfies Art. 19.16. -/
theorem judicial_remediation_saves_art19_16 (m : DigitalMeasure)
    (hRem : m.regulatoryOrJudicialRemediation = true) :
    art19_16_compliant m := by
  exact Or.inr hRem

/-- Cardinality bound: at most 4 distinct Chapter 19 violations can be flagged
    on any single digital measure. -/
theorem violation_count_upper_bound (m : DigitalMeasure) :
    (detectViolations m).length ≤ 4 := by
  unfold detectViolations
  cases m.restrictsCrossBorderData <;>
  cases m.legitimatePublicPolicyException <;>
  cases m.requiresLocalComputingFacilities <;>
  cases m.mandatesSourceCodeDisclosure <;>
  cases m.regulatoryOrJudicialRemediation <;>
  by_cases h : m.electronicTransmissionDutyBps > 0 <;>
  simp [h]

end Usmca.Chapter19
