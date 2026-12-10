/-!
# USMCA Chapter 34, Article 34.7: The 2026 Joint Review & 16-Year Sunset Clause

Formalizes the USMCA / T-MEC Article 34.7 review and sunset state machine:
  - Entry into force: July 1, 2020 (initial 16-year term expiring July 1, 2036).
  - 6-Year Joint Review (July 1, 2026):
      * If all 3 Parties (US, MX, CA) confirm in writing -> treaty extends for
        a new 16-year term (until 2042).
      * If ANY single Party withholds confirmation -> treaty enters mandatory
        annual joint review mode until either unanimous confirmation occurs
        (extending 16 years from that review year) or the 16-year sunset
        (2036) is reached, terminating the agreement.

Proves exact reachability, lock-in, rescue, and absorbing-state theorems.
-/

namespace Usmca.Chapter34

/-- Entry into force year of USMCA / T-MEC (July 1, 2020). -/
def entryIntoForceYear : Nat := 2020

/-- Statutory term length upon entry or unanimous renewal (16 years). -/
def termLengthYears : Nat := 16

/-- Initial sunset / expiration year (2020 + 16 = 2036). -/
def initialExpirationYear : Nat := entryIntoForceYear + termLengthYears

/-- First mandatory 6-year Joint Review year (2020 + 6 = 2026). -/
def firstJointReviewYear : Nat := entryIntoForceYear + 6

/-- Written confirmation votes from the three USMCA Parties at a Joint Review. -/
structure ConfirmationVotes where
  us : Bool
  mx : Bool
  ca : Bool
  deriving DecidableEq, Repr

/-- Unanimous 3-party confirmation predicate (Art. 34.7.3). -/
def ConfirmationVotes.unanimous (v : ConfirmationVotes) : Bool :=
  v.us && v.mx && v.ca

/-- Lifecycle phase of the treaty under Article 34.7. -/
inductive TreatyPhase where
  | initialPeriod
  | extended (expirationYear : Nat)
  | annualReview (expirationYear : Nat)
  | terminated (terminationYear : Nat)
  deriving DecidableEq, Repr

/-- State of the USMCA Article 34.7 state machine at a given review year. -/
structure TreatyState where
  currentYear : Nat
  phase       : TreatyPhase
  deriving DecidableEq, Repr

/-- State at the opening of the July 2026 Joint Review. -/
def initialState2026 : TreatyState :=
  { currentYear := firstJointReviewYear, phase := .initialPeriod }

/-- Single annual review transition under Article 34.7. -/
def stepReview (st : TreatyState) (v : ConfirmationVotes) : TreatyState :=
  match st.phase with
  | .terminated y =>
      { currentYear := y, phase := .terminated y }
  | .extended exp =>
      { currentYear := st.currentYear + 1, phase := .extended exp }
  | .initialPeriod =>
      if v.unanimous then
        { currentYear := st.currentYear + 1
          phase := .extended (st.currentYear + termLengthYears) }
      else
        { currentYear := st.currentYear + 1
          phase := .annualReview initialExpirationYear }
  | .annualReview exp =>
      if v.unanimous then
        { currentYear := st.currentYear + 1
          phase := .extended (st.currentYear + termLengthYears) }
      else if st.currentYear + 1 ≥ exp then
        { currentYear := exp, phase := .terminated exp }
      else
        { currentYear := st.currentYear + 1, phase := .annualReview exp }

/-- Run a sequence of annual review votes through the Art. 34.7 state machine. -/
def runSchedule (st : TreatyState) (votes : List ConfirmationVotes) : TreatyState :=
  votes.foldl stepReview st

/-- Unanimity helper: any single `false` vote makes `unanimous = false`. -/
theorem single_dissent_not_unanimous (v : ConfirmationVotes)
    (h : v.us = false ∨ v.mx = false ∨ v.ca = false) :
    v.unanimous = false := by
  unfold ConfirmationVotes.unanimous
  rcases h with h | h | h <;> simp [h]

/-- Theorem 1 (2026 Renewal): Unanimous 3-party confirmation at the 2026 Joint
    Review extends USMCA by 16 years to 2042. -/
theorem unanimous_2026_extends_to_2042 (v : ConfirmationVotes)
    (hUnan : v.unanimous = true) :
    (stepReview initialState2026 v).phase = .extended 2042 := by
  simp [stepReview, initialState2026, firstJointReviewYear, entryIntoForceYear,
        termLengthYears, hUnan]

/-- Theorem 2 (2026 Lock-in): A single Party withholding confirmation in 2026
    locks the treaty into mandatory annual review mode with a 2036 sunset. -/
theorem single_dissent_2026_locks_annual_review (v : ConfirmationVotes)
    (hDissent : v.us = false ∨ v.mx = false ∨ v.ca = false) :
    (stepReview initialState2026 v).phase = .annualReview 2036 ∧
    (stepReview initialState2026 v).currentYear = 2027 := by
  have hNo := single_dissent_not_unanimous v hDissent
  simp [stepReview, initialState2026, firstJointReviewYear, entryIntoForceYear,
        initialExpirationYear, termLengthYears, hNo]

/-- Theorem 3 (Absorbing Sunset): Once terminated, no subsequent votes can revive
    the treaty through the Art. 34.7 review mechanism. -/
theorem terminated_is_absorbing (y : Nat) (votes : List ConfirmationVotes) :
    (runSchedule { currentYear := y, phase := .terminated y } votes).phase = .terminated y := by
  induction votes with
  | nil => rfl
  | cons v vs ih =>
      simp [runSchedule, stepReview] at ih ⊢
      exact ih

/-- Helper: Extended state persists across any further steps in the window. -/
theorem extended_persists (y exp : Nat) (votes : List ConfirmationVotes) :
    (runSchedule { currentYear := y, phase := .extended exp } votes).phase = .extended exp := by
  induction votes generalizing y with
  | nil => rfl
  | cons v vs ih =>
      simp only [runSchedule, List.foldl_cons, stepReview]
      exact ih (y + 1)

/-- Theorem 4 (General Sunset Reachability): From `.annualReview exp` at year `y < exp`,
    exactly `exp - y` consecutive non-unanimous annual reviews terminate the treaty
    at `exp`. -/
theorem annual_review_without_unanimity_reaches_sunset
    (exp y : Nat) (votes : List ConfirmationVotes)
    (hLt : y < exp)
    (hLen : votes.length = exp - y)
    (hNoUnan : ∀ v ∈ votes, v.unanimous = false) :
    (runSchedule { currentYear := y, phase := .annualReview exp } votes).phase =
      .terminated exp := by
  induction votes generalizing y with
  | nil =>
      simp at hLen
      omega
  | cons v vs ih =>
      have hv : v.unanimous = false := hNoUnan v (by simp)
      have hvs : ∀ u ∈ vs, u.unanimous = false := fun u hu => hNoUnan u (by simp [hu])
      simp only [runSchedule, List.foldl_cons, stepReview, hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hEnd : y + 1 ≥ exp
      · simp only [hEnd, ↓reduceIte]
        exact terminated_is_absorbing exp vs
      · simp only [hEnd, ↓reduceIte]
        apply ih (y + 1)
        · omega
        · simp at hLen; omega
        · exact hvs

/-- Theorem 5 (2036 Guaranteed Sunset): Starting from the 2026 Joint Review,
    if all 10 annual reviews from 2026 through 2035 fail to achieve unanimity,
    USMCA is guaranteed to terminate in 2036. -/
theorem no_unanimity_2026_to_2035_guarantees_2036_termination
    (votes : List ConfirmationVotes)
    (hLen : votes.length = 10)
    (hNoUnan : ∀ v ∈ votes, v.unanimous = false) :
    (runSchedule initialState2026 votes).phase = .terminated 2036 := by
  cases votes with
  | nil => simp at hLen
  | cons v2026 rest =>
      have hv : v2026.unanimous = false := hNoUnan v2026 (by simp)
      have hRest : ∀ u ∈ rest, u.unanimous = false := fun u hu => hNoUnan u (by simp [hu])
      simp only [runSchedule, List.foldl_cons, stepReview, initialState2026,
                 firstJointReviewYear, entryIntoForceYear, initialExpirationYear,
                 termLengthYears, hv, Bool.false_eq_true, ↓reduceIte]
      exact annual_review_without_unanimity_reaches_sunset 2036 2027 rest
        (by omega) (by simp at hLen; omega) hRest

/-- Theorem 6 (Late Unanimity Rescue): If the treaty is in annual review mode
    at any year `y` prior to sunset and all 3 Parties unanimously confirm,
    the treaty immediately extends for 16 years to `y + 16` and remains extended
    for all remaining years in the schedule. -/
theorem late_unanimity_rescues_before_sunset
    (y exp : Nat) (v : ConfirmationVotes) (after : List ConfirmationVotes)
    (hUnan : v.unanimous = true) :
    (runSchedule { currentYear := y, phase := .annualReview exp } (v :: after)).phase =
      .extended (y + 16) := by
  simp only [runSchedule, List.foldl_cons, stepReview, hUnan, ↓reduceIte, termLengthYears]
  exact extended_persists (y + 1) (y + 16) after

end Usmca.Chapter34
