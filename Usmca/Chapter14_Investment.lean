/-!
# USMCA Chapter 14: Investment, ISDS Legacy Sunset & Annex 14-E Covered Contracts

Formalizes the three-tier Investor-State Dispute Settlement (ISDS) architecture
of USMCA / T-MEC Chapter 14:
  - Annex 14-C (Legacy NAFTA ISDS Sunset): 3-year transition window from entry
    into force (July 1, 2020) that expired permanently on July 1, 2023.
  - US–Canada ISDS Elimination: Canada did NOT sign Annex 14-D or Annex 14-E;
    post-July 1, 2023 ISDS between the United States and Canada is eliminated.
  - Annex 14-D (US–Mexico General ISDS): Post-legacy ISDS between the US and
    Mexico requires 30 months of domestic court litigation exhaustion before
    initiating arbitration (Art. 14.D.5.1(b)).
  - Annex 14-E (Mexico Covered Government Contracts): Investors holding covered
    government contracts in 5 privileged sectors — Oil & Gas, Power Generation,
    Telecommunications, Transportation, and Infrastructure — bypass the 30-month
    local-litigation exhaustion requirement entirely and retain full ISDS access.

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

namespace Usmca.Chapter14

/-- The three Parties to USMCA / T-MEC. -/
inductive Party where
  | US
  | MX
  | CA
  deriving DecidableEq, Repr

/-- Economic sector of the investment claim under Chapter 14 / Annex 14-E. -/
inductive InvestmentSector where
  | oilAndGas
  | powerGeneration
  | telecommunications
  | transportation
  | infrastructure
  | generalCommercial
  deriving DecidableEq, Repr

/-- Whether a sector is one of the 5 privileged Annex 14-E sectors. -/
def isPrivilegedAnnex14ESector : InvestmentSector → Bool
  | .oilAndGas          => true
  | .powerGeneration    => true
  | .telecommunications => true
  | .transportation     => true
  | .infrastructure     => true
  | .generalCommercial  => false

/-- Statutory 30-month domestic litigation exhaustion period under Annex 14-D. -/
def annex14DExhaustionMonths : Nat := 30

/-- Legacy NAFTA ISDS sunset date: July 1, 2023 (year 2023, month 7). -/
def legacySunsetYear : Nat := 2023
def legacySunsetMonth : Nat := 7

/-- An Investor-State Dispute Settlement (ISDS) claim evaluated under Chapter 14. -/
structure IsdsClaim where
  /-- Home Party of the foreign investor. -/
  investorParty            : Party
  /-- Host Party whose measure is challenged. -/
  hostParty                : Party
  /-- Year the arbitration claim is filed. -/
  claimYear                : Nat
  /-- Month the arbitration claim is filed (1–12). -/
  claimMonth               : Nat
  /-- Whether the investment was established under NAFTA prior to July 1, 2020. -/
  isLegacyNaftaInvestment  : Bool
  /-- Sector of the investment. -/
  sector                   : InvestmentSector
  /-- Whether the investor holds a Covered Government Contract under Annex 14-E. -/
  hasCoveredGovContract    : Bool
  /-- Months spent litigating the dispute in the host Party's domestic courts. -/
  domesticLitigationMonths : Nat
  deriving DecidableEq, Repr

/-- Jurisdiction determination under USMCA Chapter 14. -/
inductive IsdsJurisdiction where
  | legacyAnnex14C
  | annex14EPrivileged
  | annex14DGeneral
  | barredSameParty
  | barredCanadaEliminated
  | barredLocalRemediesUnexhausted
  deriving DecidableEq, Repr

/-- Whether the claim is filed strictly prior to the July 1, 2023 legacy sunset. -/
def isBeforeLegacySunset (c : IsdsClaim) : Prop :=
  c.claimYear < legacySunsetYear ∨
  (c.claimYear = legacySunsetYear ∧ c.claimMonth < legacySunsetMonth)

instance (c : IsdsClaim) : Decidable (isBeforeLegacySunset c) := by
  unfold isBeforeLegacySunset
  infer_instance

/-- Whether the dispute is a cross-border US–Mexico pair (either direction). -/
def isUsMexicoPair (c : IsdsClaim) : Prop :=
  (c.investorParty = .US ∧ c.hostParty = .MX) ∨
  (c.investorParty = .MX ∧ c.hostParty = .US)

instance (c : IsdsClaim) : Decidable (isUsMexicoPair c) := by
  unfold isUsMexicoPair
  infer_instance

/-- Whether the claim qualifies for the Annex 14-E privileged track. -/
def qualifiesAnnex14E (c : IsdsClaim) : Prop :=
  isUsMexicoPair c ∧
  c.hasCoveredGovContract = true ∧
  isPrivilegedAnnex14ESector c.sector = true

instance (c : IsdsClaim) : Decidable (qualifiesAnnex14E c) := by
  unfold qualifiesAnnex14E
  infer_instance

/-- Computable Chapter 14 ISDS jurisdiction evaluator. -/
def evaluateJurisdiction (c : IsdsClaim) : IsdsJurisdiction :=
  if c.investorParty = c.hostParty then
    .barredSameParty
  else if c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c then
    .legacyAnnex14C
  else if isUsMexicoPair c then
    if c.hasCoveredGovContract = true ∧ isPrivilegedAnnex14ESector c.sector = true then
      .annex14EPrivileged
    else if c.domesticLitigationMonths ≥ annex14DExhaustionMonths then
      .annex14DGeneral
    else
      .barredLocalRemediesUnexhausted
  else
    .barredCanadaEliminated

/-- Whether an ISDS jurisdiction result grants arbitral access. -/
def hasArbitralAccess : IsdsJurisdiction → Bool
  | .legacyAnnex14C                 => true
  | .annex14EPrivileged             => true
  | .annex14DGeneral                => true
  | .barredSameParty                => false
  | .barredCanadaEliminated         => false
  | .barredLocalRemediesUnexhausted => false

/-- Theorem 1 (Legacy NAFTA Sunset): No claim filed on or after July 1, 2023
    can invoke legacy Annex 14-C ISDS. -/
theorem legacy_nafta_isds_expired_after_july_2023 (c : IsdsClaim)
    (hAfter : c.claimYear > 2023 ∨ (c.claimYear = 2023 ∧ c.claimMonth ≥ 7)) :
    evaluateJurisdiction c ≠ .legacyAnnex14C := by
  have hNotBefore : ¬ isBeforeLegacySunset c := by
    unfold isBeforeLegacySunset legacySunsetYear legacySunsetMonth
    omega
  unfold evaluateJurisdiction
  by_cases hSame : c.investorParty = c.hostParty
  · simp [hSame]
  · simp only [hSame, ↓reduceIte]
    have hNotLeg : ¬ (c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c) := by
      intro h; exact hNotBefore h.2
    simp only [hNotLeg, ↓reduceIte]
    by_cases hUsMx : isUsMexicoPair c
    · simp only [hUsMx, ↓reduceIte]
      by_cases h14E : c.hasCoveredGovContract = true ∧ isPrivilegedAnnex14ESector c.sector = true
      · simp [h14E]
      · simp only [h14E, ↓reduceIte]
        by_cases h30 : c.domesticLitigationMonths ≥ annex14DExhaustionMonths <;> simp [h30]
    · simp [hUsMx]

/-- Theorem 2 (US–Canada ISDS Elimination): Any post-July 1, 2023 cross-border
    dispute involving Canada is permanently barred from ISDS. -/
theorem us_canada_post_legacy_isds_eliminated (c : IsdsClaim)
    (hDiff : c.investorParty ≠ c.hostParty)
    (hCanada : c.investorParty = .CA ∨ c.hostParty = .CA)
    (hAfter : c.claimYear > 2023 ∨ (c.claimYear = 2023 ∧ c.claimMonth ≥ 7)) :
    evaluateJurisdiction c = .barredCanadaEliminated ∧
    hasArbitralAccess (evaluateJurisdiction c) = false := by
  have hNotBefore : ¬ isBeforeLegacySunset c := by
    unfold isBeforeLegacySunset legacySunsetYear legacySunsetMonth
    omega
  have hNotUsMx : ¬ isUsMexicoPair c := by
    unfold isUsMexicoPair
    rcases hCanada with hC | hC <;> simp [hC]
  unfold evaluateJurisdiction
  have hNotLeg : ¬ (c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c) := by
    intro h; exact hNotBefore h.2
  simp [hDiff, hNotLeg, hNotUsMx, hasArbitralAccess]

/-- Theorem 3 (Annex 14-D Exhaustion Barrier): A post-sunset US–Mexico general
    claim (without an Annex 14-E covered contract in a privileged sector) with
    fewer than 30 months of domestic litigation is barred. -/
theorem us_mexico_general_requires_30_months (c : IsdsClaim)
    (hUsMx : isUsMexicoPair c)
    (hAfter : c.claimYear > 2023 ∨ (c.claimYear = 2023 ∧ c.claimMonth ≥ 7))
    (hNot14E : ¬ (c.hasCoveredGovContract = true ∧ isPrivilegedAnnex14ESector c.sector = true))
    (hShort : c.domesticLitigationMonths < 30) :
    evaluateJurisdiction c = .barredLocalRemediesUnexhausted ∧
    hasArbitralAccess (evaluateJurisdiction c) = false := by
  have hDiff : c.investorParty ≠ c.hostParty := by
    rcases hUsMx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hNotBefore : ¬ isBeforeLegacySunset c := by
    unfold isBeforeLegacySunset legacySunsetYear legacySunsetMonth
    omega
  have hNotLeg : ¬ (c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c) := by
    intro h; exact hNotBefore h.2
  have hNot30 : ¬ (c.domesticLitigationMonths ≥ annex14DExhaustionMonths) := by
    unfold annex14DExhaustionMonths
    omega
  unfold evaluateJurisdiction
  simp [hDiff, hNotLeg, hUsMx, hNot14E, hNot30, hasArbitralAccess]

/-- Theorem 4 (Annex 14-D Access at 30 Months): Once 30 months of domestic
    litigation are exhausted, a post-sunset US–Mexico general claim gains
    Annex 14-D arbitral access. -/
theorem us_mexico_general_allowed_at_30_months (c : IsdsClaim)
    (hUsMx : isUsMexicoPair c)
    (hAfter : c.claimYear > 2023 ∨ (c.claimYear = 2023 ∧ c.claimMonth ≥ 7))
    (hNot14E : ¬ (c.hasCoveredGovContract = true ∧ isPrivilegedAnnex14ESector c.sector = true))
    (h30 : c.domesticLitigationMonths ≥ 30) :
    evaluateJurisdiction c = .annex14DGeneral ∧
    hasArbitralAccess (evaluateJurisdiction c) = true := by
  have hDiff : c.investorParty ≠ c.hostParty := by
    rcases hUsMx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hNotBefore : ¬ isBeforeLegacySunset c := by
    unfold isBeforeLegacySunset legacySunsetYear legacySunsetMonth
    omega
  have hNotLeg : ¬ (c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c) := by
    intro h; exact hNotBefore h.2
  have hGe : c.domesticLitigationMonths ≥ annex14DExhaustionMonths := h30
  unfold evaluateJurisdiction
  simp [hDiff, hNotLeg, hUsMx, hNot14E, hGe, hasArbitralAccess]

/-- Theorem 5 (Annex 14-E Fast-Track Bypass): A post-sunset US–Mexico investor
    with a covered government contract in any of the 5 privileged sectors
    (oil & gas, power generation, telecom, transport, infrastructure) bypasses
    the 30-month domestic litigation requirement entirely (even at 0 months). -/
theorem annex14E_bypasses_30_month_exhaustion (c : IsdsClaim)
    (h14E : qualifiesAnnex14E c)
    (hAfter : c.claimYear > 2023 ∨ (c.claimYear = 2023 ∧ c.claimMonth ≥ 7)) :
    evaluateJurisdiction c = .annex14EPrivileged ∧
    hasArbitralAccess (evaluateJurisdiction c) = true := by
  have hUsMx := h14E.1
  have hDiff : c.investorParty ≠ c.hostParty := by
    rcases hUsMx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hNotBefore : ¬ isBeforeLegacySunset c := by
    unfold isBeforeLegacySunset legacySunsetYear legacySunsetMonth
    omega
  have hNotLeg : ¬ (c.isLegacyNaftaInvestment = true ∧ isBeforeLegacySunset c) := by
    intro h; exact hNotBefore h.2
  have hPriv : c.hasCoveredGovContract = true ∧ isPrivilegedAnnex14ESector c.sector = true :=
    ⟨h14E.2.1, h14E.2.2⟩
  unfold evaluateJurisdiction
  simp [hDiff, hNotLeg, hUsMx, hPriv, hasArbitralAccess]

/-- Theorem 6 (Domestic Investor Exclusion): An investor cannot bring a Chapter 14
    ISDS claim against its own home Party. -/
theorem domestic_investor_cannot_bring_isds (c : IsdsClaim)
    (hSame : c.investorParty = c.hostParty) :
    evaluateJurisdiction c = .barredSameParty ∧
    hasArbitralAccess (evaluateJurisdiction c) = false := by
  unfold evaluateJurisdiction
  simp [hSame, hasArbitralAccess]

/-- Theorem 7 (Legacy Transition Window): Prior to July 1, 2023, a legacy NAFTA
    investment between any two distinct USMCA Parties (including US–Canada)
    retains Annex 14-C arbitral access. -/
theorem legacy_window_allows_before_sunset (c : IsdsClaim)
    (hDiff : c.investorParty ≠ c.hostParty)
    (hLeg : c.isLegacyNaftaInvestment = true)
    (hBefore : isBeforeLegacySunset c) :
    evaluateJurisdiction c = .legacyAnnex14C ∧
    hasArbitralAccess (evaluateJurisdiction c) = true := by
  unfold evaluateJurisdiction
  simp [hDiff, hLeg, hBefore, hasArbitralAccess]

/-- Theorem 8 (Privileged Sector Exhaustiveness): All 5 Annex 14-E sectors are
    privileged, while `generalCommercial` is not. -/
theorem annex14E_privileged_sectors_iff (s : InvestmentSector) :
    isPrivilegedAnnex14ESector s = true ↔ s ≠ .generalCommercial := by
  cases s <;> decide

end Usmca.Chapter14
