import Mathlib
import AssumedCollatz.BoundedOrbits
import AssumedCollatz.OrbitDescent
import AssumedCollatz.MagicPredictorBridge

namespace AssumedCollatz

def LowValuationDensityInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    ValuationDensityAt n 2 ∧ ValuationDensityAt n 3 ∧ ValuationDensityAt n 4

theorem not_divergent_of_reaches_one (n i : ℕ) (hi : collatzOrbit n i = 1) :
    ¬ Divergent n := by
  intro hDiv
  let M :=
    max ((Finset.range (i + 1)).sup fun j => collatzOrbit n j) 1
  obtain ⟨k, hk⟩ := hDiv M
  have hbound : collatzOrbit n k ≤ M := by
    by_cases hklt : k < i + 1
    · exact le_trans
        (Finset.le_sup (f := fun j => collatzOrbit n j) (Finset.mem_range.mpr hklt))
        (Nat.le_max_left _ _)
    · have hki : i ≤ k := by omega
      have htail : collatzOrbit n k = 1 := by
        rw [show k = i + (k - i) by omega, collatzOrbit_add, hi, collatzOrbit_one]
      rw [htail]
      exact Nat.le_max_right _ _
  omega

theorem divergent_orbit_ge3 (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hDiv : Divergent n) (i : ℕ) : collatzOrbit n i ≥ 3 := by
  have hpos : collatzOrbit n i ≥ 1 := collatzOrbit_pos n (by omega) hn_odd i
  have hodd : collatzOrbit n i % 2 = 1 := collatzOrbit_odd n hn_odd i
  have hne1 : collatzOrbit n i ≠ 1 := by
    intro hi
    exact not_divergent_of_reaches_one n i hi hDiv
  omega

theorem divergent_orbit_tail (n : ℕ) (hDiv : Divergent n) (i : ℕ) :
    Divergent (collatzOrbit n i) := by
  intro M
  obtain ⟨k, hk⟩ := hDiv (M + ∑ j ∈ Finset.range (i + 1), collatzOrbit n j)
  by_cases hki : k ≥ i
  · refine ⟨k - i, ?_⟩
    have h_orbit_eq : collatzOrbit n k = collatzOrbit (collatzOrbit n i) (k - i) := by
      rw [← collatzOrbit_add, Nat.add_sub_of_le hki]
    rw [← h_orbit_eq]
    linarith [Finset.single_le_sum (fun x _ => Nat.zero_le (collatzOrbit n x))
      (Finset.mem_range.mpr (Nat.lt_succ_self i))]
  · linarith [Finset.single_le_sum (fun x _ => Nat.zero_le (collatzOrbit n x))
      (Finset.mem_range.mpr (by omega : k < i + 1))]

theorem orbit_descends_of_density_single
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1) (hDiv : Divergent n)
    (hDen : ValuationDensityAt n 2 ∧ ValuationDensityAt n 3 ∧ ValuationDensityAt n 4) :
    ∃ K : ℕ, collatzOrbit n K < n := by
  obtain ⟨h₂, h₃, h₄⟩ := hDen
  obtain ⟨K₀, hK₀⟩ :=
    density_avgVal_lower_of_criticalValuationDensities n hn hn_odd h₂ h₃ h₄
  let K₁ := K₀ + 1
  have hK₁_ge1 : K₁ ≥ 1 := by
    omega
  have h_ge3 : ∀ i : ℕ, collatzOrbit n i ≥ 3 := divergent_orbit_ge3 n hn hn_odd hDiv
  have h_avg : avgPadicVal n K₁ > 7 / 4 := hK₀ K₁ (by omega)
  have h_tv_lb : 4 * totalVal n K₁ ≥ 7 * K₁ + 1 :=
    totalVal_lower_from_avg n K₁ hK₁_ge1 h_avg
  have h_dom : 3 ^ K₁ * 2 ^ totalVal n K₁ > 10 ^ K₁ :=
    three_two_dominates_ten K₁ (totalVal n K₁) h_tv_lb
  have h_bound : 3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ ≤ 10 ^ K₁ * n :=
    orbit_H_bound n K₁ (by omega) hn_odd (fun i _ => h_ge3 i)
  refine ⟨K₁, ?_⟩
  by_contra h_ge
  push Not at h_ge
  have h1 : 3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤
      3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ :=
    Nat.mul_le_mul_left _ h_ge
  have h2 : 3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤ 10 ^ K₁ * n := by
    linarith
  have h3 : 3 ^ K₁ * 2 ^ totalVal n K₁ ≤ 10 ^ K₁ :=
    Nat.le_of_mul_le_mul_right h2 (by omega)
  linarith

theorem not_divergent_of_densityDiv (hDensity : LowValuationDensityInputDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn hn_odd hDiv
  obtain ⟨k, hk⟩ :=
    orbit_descends_of_density_single n hn hn_odd hDiv (hDensity n hn hn_odd hDiv)
  have hk_ge3 : collatzOrbit n k ≥ 3 := divergent_orbit_ge3 n hn hn_odd hDiv k
  have hk_odd : collatzOrbit n k % 2 = 1 := collatzOrbit_odd n hn_odd k
  exact ih (collatzOrbit n k) hk hk_ge3 hk_odd (divergent_orbit_tail n hDiv k)

theorem collatz_of_not_divergent_no_cycles
    (hND : ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture := by
  intro n hn hn_odd
  by_cases hn1 : n = 1
  · exact ⟨0, by simp [hn1]⟩
  · have hn3 : n ≥ 3 := by omega
    exact reaches_one_of_not_divergent_no_cycles n hn hn_odd (hND n hn3 hn_odd) hNC

theorem collatz_conjecture_meaningful
    (hDensity : LowValuationDensityInputDiv)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture :=
  collatz_of_not_divergent_no_cycles
    (not_divergent_of_densityDiv hDensity)
    hNC

theorem collatz_conjecture_meaningful_of_predictor_sqrtDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueSqrtConsequencesDiv)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture :=
  collatz_of_not_divergent_no_cycles
    (not_divergent_of_predictor_eventualCriticalResidueSqrtConsequencesDiv
      hPredictor hBridge)
    hNC

theorem collatz_conjecture_meaningful_of_predictor_boundedErrorDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueBoundedErrorConsequencesDiv)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture :=
  collatz_of_not_divergent_no_cycles
    (not_divergent_of_predictor_eventualCriticalResidueBoundedErrorConsequencesDiv
      hPredictor hBridge)
    hNC

theorem collatz_conjecture_meaningful_of_predictor_poleDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDensityPoleConsequencesDiv)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture :=
  collatz_of_not_divergent_no_cycles
    (not_divergent_of_predictor_criticalResidueDensityPoleConsequencesDiv
      hPredictor hBridge)
    hNC

theorem collatz_conjecture_meaningful_of_predictor_centeredDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueCenteredConsequencesDiv)
    (hNC : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    CollatzConjecture :=
  collatz_of_not_divergent_no_cycles
    (not_divergent_of_predictor_centeredConsequencesDiv hPredictor hBridge)
    hNC

end AssumedCollatz
