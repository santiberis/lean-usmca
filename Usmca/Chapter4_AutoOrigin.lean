/-!
# USMCA Chapter 4: Automotive Rules of Origin (Appendix to Annex 4-B)

Formalizes the post-2023 full phase-in Automotive Rules of Origin under the
United States–Mexico–Canada Agreement (USMCA / T-MEC), Chapter 4, Appendix to
Annex 4-B:
  - 75% Regional Value Content (RVC) for passenger vehicles and light trucks (Art. 3)
  - 70% North American Steel & 70% North American Aluminum **annual corporate/firm
    purchase** requirements across North America (Art. 6 — measured on annual producer
    purchases, not per-vehicle content)
  - 40% Labor Value Content (LVC) for passenger vehicles and 45% for light trucks,
    where `$16.00 USD/hr` is the **High-Wage LVC component** qualifying threshold
    (Art. 7 — not a standalone plant-wide tariff cliff; here `avgHourlyWageCents`
    models the qualifying high-wage LVC component wage rate)

Proves exact tariff eligibility and tariff-cliff theorems:
  - 0% preferential duty iff all pillars are satisfied
  - 2.5% MFN duty (250 bps) for non-qualifying passenger vehicles
  - 25.0% MFN duty (2500 bps, "Chicken Tax") for non-qualifying light trucks
  - Failing any single pillar by 1% (or $0.01/hr on wage) triggers the full MFN cliff.
-/

namespace Usmca.Chapter4

/-- Vehicle classification under USMCA Appendix to Annex 4-B. -/
inductive VehicleClass where
  | passengerVehicle
  | lightTruck
  deriving DecidableEq, Repr

/-- An automotive shipment evaluated for USMCA Chapter 4 preferential origin. -/
structure AutoShipment where
  vehicleClass       : VehicleClass
  /-- Regional Value Content percentage (0–100). -/
  rvcPct             : Nat
  /-- Annual corporate/firm North American steel purchase percentage (Art. 6, 0–100; not per-vehicle). -/
  steelPct           : Nat
  /-- Annual corporate/firm North American aluminum purchase percentage (Art. 6, 0–100; not per-vehicle). -/
  aluminumPct        : Nat
  /-- Labor Value Content percentage (0–100). -/
  lvcPct             : Nat
  /-- High-Wage LVC component hourly base wage in USD cents (Art. 7: ≥ $16.00/hr = 1600 cents/hr). -/
  avgHourlyWageCents : Nat
  deriving DecidableEq, Repr

/-- Art. 3: 75% Regional Value Content threshold (full phase-in). -/
def rvcThreshold : Nat := 75

/-- Art. 6: 70% North American steel purchase threshold. -/
def steelThreshold : Nat := 70

/-- Art. 6: 70% North American aluminum purchase threshold. -/
def aluminumThreshold : Nat := 70

/-- Art. 7: Labor Value Content threshold (40% passenger cars, 45% light trucks). -/
def lvcThreshold : VehicleClass → Nat
  | .passengerVehicle => 40
  | .lightTruck       => 45

/-- Art. 7: Minimum high-wage threshold ($16.00 USD/hr = 1600 cents/hr). -/
def wageThresholdCents : Nat := 1600

/-- U.S. MFN tariff rates in basis points (100 bps = 1%).
    2.5% for passenger vehicles; 25.0% ("Chicken Tax") for light trucks. -/
def mfnTariffBps : VehicleClass → Nat
  | .passengerVehicle => 250
  | .lightTruck       => 2500

/-- Propositional origin qualification predicate (all 5 quantitative pillars). -/
def qualifiesOrigin (s : AutoShipment) : Prop :=
  s.rvcPct ≥ rvcThreshold ∧
  s.steelPct ≥ steelThreshold ∧
  s.aluminumPct ≥ aluminumThreshold ∧
  s.lvcPct ≥ lvcThreshold s.vehicleClass ∧
  s.avgHourlyWageCents ≥ wageThresholdCents

instance (s : AutoShipment) : Decidable (qualifiesOrigin s) := by
  unfold qualifiesOrigin
  infer_instance

/-- Applicable tariff in basis points: 0 bps if originating, MFN cliff otherwise. -/
def applicableTariffBps (s : AutoShipment) : Nat :=
  if qualifiesOrigin s then 0 else mfnTariffBps s.vehicleClass

/-- MFN tariff is strictly positive for every vehicle class. -/
theorem mfnTariffBps_pos (vc : VehicleClass) : mfnTariffBps vc > 0 := by
  cases vc <;> decide

/-- Exact characterization: a shipment receives 0% preferential duty if and only
    if it satisfies all USMCA Chapter 4 origin pillars. -/
theorem preferential_zero_tariff_iff (s : AutoShipment) :
    applicableTariffBps s = 0 ↔ qualifiesOrigin s := by
  unfold applicableTariffBps
  by_cases h : qualifiesOrigin s
  · simp [h]
  · simp [h]
    have hpos := mfnTariffBps_pos s.vehicleClass
    omega

/-- Non-qualifying passenger vehicles pay the full 2.5% (250 bps) MFN tariff. -/
theorem mfn_cliff_passenger (s : AutoShipment)
    (hClass : s.vehicleClass = .passengerVehicle)
    (hFail : ¬ qualifiesOrigin s) :
    applicableTariffBps s = 250 := by
  unfold applicableTariffBps
  simp [hFail, hClass, mfnTariffBps]

/-- Non-qualifying light trucks pay the full 25.0% (2500 bps) MFN tariff. -/
theorem mfn_cliff_light_truck (s : AutoShipment)
    (hClass : s.vehicleClass = .lightTruck)
    (hFail : ¬ qualifiesOrigin s) :
    applicableTariffBps s = 2500 := by
  unfold applicableTariffBps
  simp [hFail, hClass, mfnTariffBps]

/-- 1% RVC Cliff (Passenger): 74% RVC triggers the full 2.5% MFN tariff,
    regardless of how high steel, aluminum, LVC, or wages are. -/
theorem rvc_one_pct_cliff_passenger (s : AutoShipment)
    (hClass : s.vehicleClass = .passengerVehicle)
    (hRvc : s.rvcPct = 74) :
    applicableTariffBps s = 250 := by
  apply mfn_cliff_passenger s hClass
  unfold qualifiesOrigin rvcThreshold
  omega

/-- 1% RVC Cliff (Light Truck): 74% RVC triggers the full 25.0% Chicken Tax cliff. -/
theorem rvc_one_pct_cliff_light_truck (s : AutoShipment)
    (hClass : s.vehicleClass = .lightTruck)
    (hRvc : s.rvcPct = 74) :
    applicableTariffBps s = 2500 := by
  apply mfn_cliff_light_truck s hClass
  unfold qualifiesOrigin rvcThreshold
  omega

/-- 1% Steel Cliff: 69% North American steel triggers the full MFN tariff. -/
theorem steel_one_pct_cliff (s : AutoShipment)
    (hSteel : s.steelPct = 69) :
    applicableTariffBps s = mfnTariffBps s.vehicleClass := by
  have hFail : ¬ qualifiesOrigin s := by
    unfold qualifiesOrigin steelThreshold
    omega
  unfold applicableTariffBps
  simp [hFail]

/-- 1% Aluminum Cliff: 69% North American aluminum triggers the full MFN tariff. -/
theorem aluminum_one_pct_cliff (s : AutoShipment)
    (hAlum : s.aluminumPct = 69) :
    applicableTariffBps s = mfnTariffBps s.vehicleClass := by
  have hFail : ¬ qualifiesOrigin s := by
    unfold qualifiesOrigin aluminumThreshold
    omega
  unfold applicableTariffBps
  simp [hFail]

/-- 1% LVC Cliff (Passenger): 39% LVC triggers the full 2.5% MFN tariff. -/
theorem lvc_one_pct_cliff_passenger (s : AutoShipment)
    (hClass : s.vehicleClass = .passengerVehicle)
    (hLvc : s.lvcPct = 39) :
    applicableTariffBps s = 250 := by
  apply mfn_cliff_passenger s hClass
  unfold qualifiesOrigin
  rw [hClass]
  simp [lvcThreshold]
  omega

/-- 1% LVC Cliff (Light Truck): 44% LVC triggers the full 25.0% Chicken Tax cliff. -/
theorem lvc_one_pct_cliff_light_truck (s : AutoShipment)
    (hClass : s.vehicleClass = .lightTruck)
    (hLvc : s.lvcPct = 44) :
    applicableTariffBps s = 2500 := by
  apply mfn_cliff_light_truck s hClass
  unfold qualifiesOrigin
  rw [hClass]
  simp [lvcThreshold]
  omega

/-- $0.01/hr High-Wage LVC Component Cliff: if the High-Wage LVC component wage falls to
    $15.99/hr (1599 cents), that labor fails to qualify toward the Art. 7 LVC component,
    triggering the MFN tariff when the shipment relies on that component to meet LVC. -/
theorem wage_one_cent_cliff (s : AutoShipment)
    (hWage : s.avgHourlyWageCents = 1599) :
    applicableTariffBps s = mfnTariffBps s.vehicleClass := by
  have hFail : ¬ qualifiesOrigin s := by
    unfold qualifiesOrigin wageThresholdCents
    omega
  unfold applicableTariffBps
  simp [hFail]

/-- Boundary sufficiency: exact threshold compliance yields 0% duty for both
    passenger vehicles and light trucks. -/
theorem boundary_passenger_zero_duty :
    applicableTariffBps
      { vehicleClass := .passengerVehicle
        rvcPct := 75, steelPct := 70, aluminumPct := 70
        lvcPct := 40, avgHourlyWageCents := 1600 } = 0 := by
  decide

theorem boundary_light_truck_zero_duty :
    applicableTariffBps
      { vehicleClass := .lightTruck
        rvcPct := 75, steelPct := 70, aluminumPct := 70
        lvcPct := 45, avgHourlyWageCents := 1600 } = 0 := by
  decide

/-- Light truck qualification strictly implies passenger vehicle qualification
    under identical content and wage metrics. -/
theorem light_truck_stricter_than_passenger (s : AutoShipment)
    (hTruck : s.vehicleClass = .lightTruck)
    (hQual : qualifiesOrigin s) :
    qualifiesOrigin { s with vehicleClass := .passengerVehicle } := by
  unfold qualifiesOrigin at hQual ⊢
  rw [hTruck] at hQual
  simp [lvcThreshold] at hQual ⊢
  omega

/-- Classification cliff witness: a vehicle with 42% LVC qualifies for 0% duty
    as a passenger vehicle, but suffers the 25% (2500 bps) tariff cliff if
    classified as a light truck. -/
theorem classification_cliff_42_lvc :
    ∃ rvc steel alum lvc wage : Nat,
      applicableTariffBps
        { vehicleClass := .passengerVehicle
          rvcPct := rvc, steelPct := steel, aluminumPct := alum
          lvcPct := lvc, avgHourlyWageCents := wage } = 0 ∧
      applicableTariffBps
        { vehicleClass := .lightTruck
          rvcPct := rvc, steelPct := steel, aluminumPct := alum
          lvcPct := lvc, avgHourlyWageCents := wage } = 2500 := by
  refine ⟨75, 70, 70, 42, 1600, ?_, ?_⟩ <;> decide

end Usmca.Chapter4
