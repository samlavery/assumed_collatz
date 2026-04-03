












import AssumedCollatz.Density

namespace AssumedCollatz





theorem orbit_H_bound (n K : ℕ) (_hn : n ≥ 1) (_hn_odd : n % 2 = 1)
    (h_ge3 : ∀ i, i < K → collatzOrbit n i ≥ 3) :
    3 ^ K * 2 ^ totalVal n K * collatzOrbit n K ≤ 10 ^ K * n := by
  induction K with
  | zero => simp [totalVal]
  | succ K ih =>
    
    have ih_hyp : ∀ i, i < K → collatzOrbit n i ≥ 3 := fun i hi => h_ge3 i (by omega)
    have hK_ge3 : collatzOrbit n K ≥ 3 := h_ge3 K (by omega)
    
    set m := collatzOrbit n K with hm_def
    set vK := padicValNat 2 (3 * m + 1) with hvK_def
    
    have h_mul : collatzOrbit n (K + 1) * 2 ^ vK = 3 * m + 1 := by
      simp only [collatzOrbit_succ]
      exact collatzOdd_mul_pow m
    
    have h_tv : totalVal n (K + 1) = totalVal n K + vK := totalVal_succ n K
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    
    have h_3m1_le : 3 * (3 * m + 1) ≤ 10 * m := by omega
    
    
    set A := 3 ^ K * 2 ^ totalVal n K with hA_def
    have hih : A * m ≤ 10 ^ K * n := by
      have := ih ih_hyp; linarith
    calc 3 ^ (K + 1) * 2 ^ totalVal n (K + 1) * collatzOrbit n (K + 1)
        = 3 ^ K * 3 * (2 ^ totalVal n K * 2 ^ vK) * collatzOrbit n (K + 1) := by
          rw [pow_succ, h_tv, pow_add]
      _ = 3 * A * (collatzOrbit n (K + 1) * 2 ^ vK) := by
          rw [hA_def]; ring
      _ = 3 * A * (3 * m + 1) := by rw [h_mul]
      _ ≤ 10 * (A * m) := by nlinarith
      _ ≤ 10 * (10 ^ K * n) := by nlinarith
      _ = 10 ^ (K + 1) * n := by ring





theorem totalVal_lower_bound (n K : ℕ) (hK : K ≥ 1)
    (h : avgPadicVal n K > 7 / 4) :
    4 * totalVal n K ≥ 7 * K + 1 :=
  totalVal_lower_from_avg n K hK h


theorem power_dominates (K V : ℕ) (h : 4 * V ≥ 7 * K + 1) :
    (3 ^ K * 2 ^ V) ^ 4 > (10 ^ K) ^ 4 := by
  
  
  
  have h2V : 2 ^ (4 * V) ≥ 2 ^ (7 * K + 1) := Nat.pow_le_pow_right (by norm_num) h
  have h3_expand : (3 ^ K) ^ 4 = 81 ^ K := by
    have : (3 : ℕ) ^ 4 = 81 := by norm_num
    rw [← pow_mul, mul_comm, pow_mul, this]
  have h2_expand : (2 ^ V) ^ 4 = 2 ^ (4 * V) := by
    rw [← pow_mul, mul_comm]
  have h10_expand : (10 ^ K) ^ 4 = 10000 ^ K := by
    have : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [← pow_mul, mul_comm, pow_mul, this]
  have h81_128 : 81 ^ K * 128 ^ K = 10368 ^ K := by
    rw [← mul_pow]; norm_num
  have h_key : 2 * 10368 ^ K ≤ (3 ^ K * 2 ^ V) ^ 4 := by
    calc (3 ^ K * 2 ^ V) ^ 4
        = (3 ^ K) ^ 4 * (2 ^ V) ^ 4 := mul_pow _ _ _
      _ = 81 ^ K * 2 ^ (4 * V) := by rw [h3_expand, h2_expand]
      _ ≥ 81 ^ K * 2 ^ (7 * K + 1) := Nat.mul_le_mul_left _ h2V
      _ = 81 ^ K * (2 ^ (7 * K) * 2 ^ 1) := by rw [pow_add]
      _ = 2 * (81 ^ K * 2 ^ (7 * K)) := by ring
      _ = 2 * (81 ^ K * 128 ^ K) := by
            congr 2; rw [show (128 : ℕ) = 2 ^ 7 from by norm_num, ← pow_mul]
      _ = 2 * 10368 ^ K := by rw [h81_128]
  calc (10 ^ K) ^ 4 = 10000 ^ K := h10_expand
    _ < 2 * 10368 ^ K := by
        have hge : 10368 ^ K ≥ 10000 ^ K := Nat.pow_le_pow_left (by norm_num) K
        
        have hpos : 10000 ^ K ≥ 1 := Nat.one_le_pow K 10000 (by norm_num)
        linarith
    _ ≤ (3 ^ K * 2 ^ V) ^ 4 := h_key


theorem nat_fourthpow_strict_mono (a b : ℕ) (hab : a ^ 4 > b ^ 4) : a > b := by
  by_contra hle
  push Not at hle
  have : a ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hle 4
  omega


theorem three_two_dominates_ten (K V : ℕ) (h : 4 * V ≥ 7 * K + 1) :
    3 ^ K * 2 ^ V > 10 ^ K := by
  apply nat_fourthpow_strict_mono
  exact power_dominates K V h








theorem orbit_descends_of_density_input (hDensity : LowValuationDensityInput)
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1) :
    ∃ K : ℕ, collatzOrbit n K < n := by
  obtain ⟨K₀, hK₀⟩ := density_avgVal_lower hDensity n hn hn_odd
  by_cases h_one : ∃ i ≤ K₀, collatzOrbit n i = 1
  · obtain ⟨i, _, hi⟩ := h_one
    exact ⟨i, by rw [hi]; omega⟩
  · push Not at h_one
    have h_ge3 : ∀ i ≤ K₀, collatzOrbit n i ≥ 3 := by
      intro i hi
      have hodd : collatzOrbit n i % 2 = 1 := collatzOrbit_odd n hn_odd i
      have hne1 : collatzOrbit n i ≠ 1 := h_one i hi
      omega
    set K₁ := K₀ + 1 with hK₁_def
    have hK₁_ge1 : K₁ ≥ 1 := by omega
    
    have h_ge3_K₁ : ∀ i, i < K₁ → collatzOrbit n i ≥ 3 := by
      intro i hi
      exact h_ge3 i (by omega)
    
    have hK₁_ge_K₀ : K₁ ≥ K₀ := by omega
    have h_avg : avgPadicVal n K₁ > 7 / 4 := hK₀ K₁ hK₁_ge_K₀
    
    have h_tv_lb : 4 * totalVal n K₁ ≥ 7 * K₁ + 1 :=
      totalVal_lower_bound n K₁ hK₁_ge1 h_avg
    
    have h_dom : 3 ^ K₁ * 2 ^ totalVal n K₁ > 10 ^ K₁ :=
      three_two_dominates_ten K₁ (totalVal n K₁) h_tv_lb
    
    have h_bound : 3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ ≤ 10 ^ K₁ * n :=
      orbit_H_bound n K₁ (by omega) hn_odd h_ge3_K₁
    
    
    
    
    have h_orbit_lt : collatzOrbit n K₁ < n := by
      by_contra h_ge
      push Not at h_ge
      
      
      
      have h1 : 3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤ 3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ :=
        Nat.mul_le_mul_left _ h_ge
      
      have h2 : 3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤ 10 ^ K₁ * n := by linarith
      have hn_pos : n ≥ 3 := hn
      have h3 : 3 ^ K₁ * 2 ^ totalVal n K₁ ≤ 10 ^ K₁ := Nat.le_of_mul_le_mul_right h2 (by omega)
      linarith
    exact ⟨K₁, h_orbit_lt⟩





theorem collatz_reaches_one_odd (hDensity : LowValuationDensityInput)
    (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1) :
    ∃ k : ℕ, collatzOrbit n k = 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hn3 : n ≥ 3 := by omega
      obtain ⟨K, hK⟩ := orbit_descends_of_density_input hDensity n hn3 hn_odd
      have hpos := collatzOrbit_pos n hn hn_odd K
      have hodd := collatzOrbit_odd n hn_odd K
      obtain ⟨j, hj⟩ := ih (collatzOrbit n K) hK hpos hodd
      exact ⟨K + j, by rw [collatzOrbit_add, hj]⟩

end AssumedCollatz
