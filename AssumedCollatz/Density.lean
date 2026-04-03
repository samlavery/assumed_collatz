













import AssumedCollatz.Axioms
import AssumedCollatz.Collatz

namespace AssumedCollatz




private theorem nat_ge_four_indicators (v : ℕ) :
    v ≥ (if v ≥ 1 then 1 else 0) + (if v ≥ 2 then 1 else 0) +
      (if v ≥ 3 then 1 else 0) + (if v ≥ 4 then 1 else 0) := by
  split_ifs <;> omega


theorem totalVal_ge_four_counts (n K : ℕ) :
    totalVal n K ≥ orbitValCount n K 1 + orbitValCount n K 2 +
      orbitValCount n K 3 + orbitValCount n K 4 := by
  simp only [totalVal, orbitValCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact nat_ge_four_indicators _




theorem orbitValCount_one_eq (n K : ℕ) (_hn : n ≥ 1) (hn_odd : n % 2 = 1) :
    orbitValCount n K 1 = K := by
  simp only [orbitValCount]
  have h : ∀ i ∈ Finset.range K,
      (if padicValNat 2 (3 * collatzOrbit n i + 1) ≥ 1 then (1 : ℕ) else 0) = 1 := by
    intro i _
    have h_odd := collatzOrbit_odd n hn_odd i
    have := padicVal_3n_add_1_pos (collatzOrbit n i) h_odd
    exact if_pos (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]




theorem totalVal_lower_from_avg (n K : ℕ) (hK : K ≥ 1)
    (h : avgPadicVal n K > 7 / 4) :
    4 * totalVal n K ≥ 7 * K + 1 := by
  have hK_pos : (K : ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have havg_eq : avgPadicVal n K = (totalVal n K : ℝ) / K := by
    unfold avgPadicVal; simp [totalVal]
  rw [havg_eq] at h
  have h4 : 4 * (totalVal n K : ℝ) > 7 * K := by
    have : (totalVal n K : ℝ) > 7 / 4 * K := by
      rwa [gt_iff_lt, lt_div_iff₀ hK_pos] at h
    linarith
  have h4_nat : (7 * K : ℤ) < 4 * (totalVal n K : ℤ) := by exact_mod_cast h4
  omega











theorem density_avgVal_lower (hDensity : LowValuationDensityInput)
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, avgPadicVal n K > 7 / 4 := by
  have hε : (0 : ℝ) < 1 / 64 := by norm_num
  obtain ⟨h₂, h₃, h₄⟩ := hDensity n hn hn_odd
  obtain ⟨K₂, hK₂⟩ := h₂ (1/64) hε
  obtain ⟨K₃, hK₃⟩ := h₃ (1/64) hε
  obtain ⟨K₄, hK₄⟩ := h₄ (1/64) hε
  refine ⟨max (max K₂ (max K₃ K₄)) 1, fun K hK => ?_⟩
  have hK_ge1 : K ≥ 1 := by omega
  have hK_pos : (K : ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  
  have hd₂ := hK₂ K (by omega)
  have hd₃ := hK₃ K (by omega)
  have hd₄ := hK₄ K (by omega)
  
  have hc₂ : (orbitValCount n K 2 : ℝ) / K > 1 / 2 - 1 / 64 := by
    have := (abs_lt.mp hd₂).1
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at this
    linarith
  have hc₃ : (orbitValCount n K 3 : ℝ) / K > 1 / 4 - 1 / 64 := by
    have := (abs_lt.mp hd₃).1
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℝ) ^ 2 = 4 from by norm_num] at this
    linarith
  have hc₄ : (orbitValCount n K 4 : ℝ) / K > 1 / 8 - 1 / 64 := by
    have := (abs_lt.mp hd₄).1
    simp only [show (4 : ℕ) - 1 = 3 from rfl, show (2 : ℝ) ^ 3 = 8 from by norm_num] at this
    linarith
  
  have hc₂_val : (orbitValCount n K 2 : ℝ) > (1 / 2 - 1 / 64) * K := by
    have h := hc₂; rw [gt_iff_lt] at h ⊢; rwa [lt_div_iff₀ hK_pos] at h
  have hc₃_val : (orbitValCount n K 3 : ℝ) > (1 / 4 - 1 / 64) * K := by
    have h := hc₃; rw [gt_iff_lt] at h ⊢; rwa [lt_div_iff₀ hK_pos] at h
  have hc₄_val : (orbitValCount n K 4 : ℝ) > (1 / 8 - 1 / 64) * K := by
    have h := hc₄; rw [gt_iff_lt] at h ⊢; rwa [lt_div_iff₀ hK_pos] at h
  
  have h_lc := totalVal_ge_four_counts n K
  have h_c1 := orbitValCount_one_eq n K (by omega) hn_odd
  
  have h_lc_real : (totalVal n K : ℝ) ≥
      K + (orbitValCount n K 2 : ℝ) + (orbitValCount n K 3 : ℝ) +
        (orbitValCount n K 4 : ℝ) := by
    have : totalVal n K ≥ K + orbitValCount n K 2 + orbitValCount n K 3 +
        orbitValCount n K 4 := by have := h_lc; have := h_c1; omega
    exact_mod_cast this
  
  have havg : avgPadicVal n K = (totalVal n K : ℝ) / K := by
    unfold avgPadicVal; simp [totalVal]
  rw [havg]
  
  have h_total : (totalVal n K : ℝ) > (117 / 64) * K := by
    have : (1 / 2 - 1 / 64) + (1 / 4 - 1 / 64) + (1 / 8 - 1 / 64) = (53 : ℝ) / 64 := by
      ring
    nlinarith
  rw [gt_iff_lt, lt_div_iff₀ hK_pos]
  nlinarith

end AssumedCollatz
