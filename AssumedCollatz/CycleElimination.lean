














import AssumedCollatz.Density

namespace AssumedCollatz




theorem cycle_orbit_periodic (n K : ℕ) (hcycle : collatzOrbit n K = n) (j : ℕ) :
    collatzOrbit n (K + j) = collatzOrbit n j := by
  rw [collatzOrbit_add, hcycle]


theorem cycle_orbit_mul (n K : ℕ) (hcycle : collatzOrbit n K = n) (m : ℕ) :
    collatzOrbit n (m * K) = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, collatzOrbit_add, ih, hcycle]


theorem cycle_totalVal_mul (n K : ℕ) (hcycle : collatzOrbit n K = n) (m : ℕ) :
    totalVal n (m * K) = m * totalVal n K := by
  induction m with
  | zero => simp [totalVal]
  | succ m ih =>
    have hstep : (m + 1) * K = m * K + K := by ring
    simp only [totalVal, hstep, Finset.sum_range_add]
    have hperiod : ∀ i : ℕ, i ∈ Finset.range K →
        padicValNat 2 (3 * collatzOrbit n (m * K + i) + 1) =
        padicValNat 2 (3 * collatzOrbit n i + 1) := by
      intro i _
      congr 2
      rw [collatzOrbit_add, cycle_orbit_mul n K hcycle m]
    simp only [Finset.sum_congr rfl hperiod]
    simp only [totalVal] at ih
    linarith


theorem cycle_avgVal_invariant (n K : ℕ) (hcycle : collatzOrbit n K = n)
    (hK : K ≥ 1) (m : ℕ) (hm : m ≥ 1) :
    avgPadicVal n (m * K) = avgPadicVal n K := by
  have hnum : (Finset.range (m * K)).sum (fun i =>
      (padicValNat 2 (3 * collatzOrbit n i + 1) : ℝ)) =
      (m : ℝ) * (Finset.range K).sum (fun i =>
        (padicValNat 2 (3 * collatzOrbit n i + 1) : ℝ)) := by
    have heq : (Finset.range (m * K)).sum (fun i =>
        (padicValNat 2 (3 * collatzOrbit n i + 1) : ℝ)) = (totalVal n (m * K) : ℝ) := by
      simp [totalVal]
    have htv : (Finset.range K).sum (fun i =>
        (padicValNat 2 (3 * collatzOrbit n i + 1) : ℝ)) = (totalVal n K : ℝ) := by
      simp [totalVal]
    rw [heq, cycle_totalVal_mul n K hcycle m]
    push_cast
    rw [← htv]
  have hK_pos : (K : ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hm_pos : (m : ℝ) > 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  simp [avgPadicVal, hnum]
  field_simp [hK_pos.ne', hm_pos.ne']




theorem orbit_one_propagates (n K : ℕ) (hn_gt : n > 1) (hK_pos : K ≥ 1)
    (hcycle : collatzOrbit n K = n)
    (j : ℕ) (hj : collatzOrbit n j = 1) : False := by
  suffices h : ∀ j' : ℕ, collatzOrbit n j' = 1 → collatzOrbit n K = 1 by
    have := h j hj; rw [this] at hcycle; omega
  intro j'
  induction j' using Nat.strong_induction_on with
  | h j' IH =>
    intro hj'
    by_cases hlt : j' < K
    · have hKj' : K = j' + (K - j') := by omega
      rw [hKj', collatzOrbit_add, hj', collatzOrbit_one]
    · have hred : collatzOrbit n (j' - K) = 1 := by
        have hj'K : j' = K + (j' - K) := by omega
        rw [hj'K, collatzOrbit_add, hcycle] at hj'
        exact hj'
      exact IH (j' - K) (Nat.sub_lt (by omega) (by omega)) hred


theorem cycle_orbit_ge3 (n K : ℕ) (hn_gt : n > 1) (hn_odd : n % 2 = 1)
    (hK_pos : K ≥ 1) (hcycle : collatzOrbit n K = n) (j : ℕ) :
    collatzOrbit n j ≥ 3 := by
  have hn_pos : n ≥ 1 := by omega
  obtain ⟨hodd, hpos⟩ := collatzOrbit_odd_and_pos n hn_pos hn_odd j
  suffices h : collatzOrbit n j ≠ 1 by omega
  intro heq1
  exact orbit_one_propagates n K hn_gt hK_pos hcycle j heq1




theorem cycle_H_bound (n K : ℕ) (hn_gt : n > 1) (hn_odd : n % 2 = 1)
    (hK_pos : K ≥ 1) (hcycle : collatzOrbit n K = n) :
    3 ^ K * 2 ^ totalVal n K ≤ 10 ^ K := by
  have hge3 : ∀ j : ℕ, collatzOrbit n j ≥ 3 :=
    fun j => cycle_orbit_ge3 n K hn_gt hn_odd hK_pos hcycle j
  have Hbound : ∀ j : ℕ, 3 ^ j * 2 ^ totalVal n j * collatzOrbit n j ≤ 10 ^ j * n := by
    intro j
    induction j with
    | zero => simp [totalVal]
    | succ j ih =>
      rw [totalVal_succ]
      set m_j := collatzOrbit n j
      set v_j := padicValNat 2 (3 * m_j + 1)
      have hstep : 2 ^ v_j * collatzOrbit n (j + 1) = 3 * m_j + 1 := by
        rw [collatzOrbit_succ, mul_comm]; exact collatzOdd_mul_pow m_j
      have hm_ge3 : m_j ≥ 3 := hge3 j
      have hineq : 3 * (3 * m_j + 1) ≤ 10 * m_j := by omega
      have expand : 3 ^ (j + 1) * 2 ^ (totalVal n j + v_j) * collatzOrbit n (j + 1) =
          3 * (3 ^ j * 2 ^ totalVal n j) * (2 ^ v_j * collatzOrbit n (j + 1)) := by
        rw [pow_succ, pow_add]; ring
      rw [expand, hstep]
      calc 3 * (3 ^ j * 2 ^ totalVal n j) * (3 * m_j + 1)
          = (3 ^ j * 2 ^ totalVal n j) * (3 * (3 * m_j + 1)) := by ring
        _ ≤ (3 ^ j * 2 ^ totalVal n j) * (10 * m_j) :=
              Nat.mul_le_mul_left _ hineq
        _ = 10 * (3 ^ j * 2 ^ totalVal n j * m_j) := by ring
        _ ≤ 10 * (10 ^ j * n) := Nat.mul_le_mul_left 10 ih
        _ = 10 ^ (j + 1) * n := by ring
  have hK_spec := Hbound K
  rw [hcycle] at hK_spec
  exact Nat.le_of_mul_le_mul_right hK_spec (by omega)







theorem cycle_totalVal_lower (hDensity : LowValuationDensityInput)
    (n K : ℕ) (hn_gt : n > 1) (hn_odd : n % 2 = 1)
    (hK_pos : K ≥ 1) (hcycle : collatzOrbit n K = n)
    (_hK_large : K ≥ 186265759595698) :
    4 * totalVal n K ≥ 7 * K + 1 := by
  have hn_ge3 : n ≥ 3 := by omega
  obtain ⟨K₀, hK₀⟩ := density_avgVal_lower hDensity n hn_ge3 hn_odd
  
  have hmK_ge : (K₀ / K + 1) * K ≥ K₀ := by
    have hdiv : K * (K₀ / K) + K₀ % K = K₀ := Nat.div_add_mod K₀ K
    have hmod : K₀ % K < K := Nat.mod_lt K₀ (by omega)
    nlinarith
  have hm_pos : K₀ / K + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
  
  have havg_gt := hK₀ ((K₀ / K + 1) * K) hmK_ge
  
  rw [cycle_avgVal_invariant n K hcycle (by omega) (K₀ / K + 1) hm_pos] at havg_gt
  
  exact totalVal_lower_from_avg n K hK_pos havg_gt












theorem no_nontrivial_cycles (hDensity : LowValuationDensityInput)
    (hMinCycle : MinCycleBound) : ∀ n K : ℕ, ¬ NontrivialCycle n K := by
  intro n K hcycle
  obtain ⟨hn_gt, hn_odd, hK_pos, hcycle_eq⟩ := hcycle
  have hK_large := hMinCycle n K hn_gt hn_odd hcycle_eq
  have hHbound := cycle_H_bound n K hn_gt hn_odd hK_pos hcycle_eq
  have hVlower := cycle_totalVal_lower hDensity n K hn_gt hn_odd hK_pos hcycle_eq hK_large
  set V := totalVal n K
  
  have h2V : 2 ^ (4 * V) ≥ 2 ^ (7 * K + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  
  have h81_128 : 81 ^ K * 2 ^ (7 * K + 1) = 2 * 10368 ^ K := by
    have h10368 : (10368 : ℕ) = 81 * 128 := by norm_num
    rw [h10368, mul_pow, pow_add, pow_mul, pow_one]
    ring
  
  have hLHS : (3 ^ K * 2 ^ V) ^ 4 ≥ 2 * 10368 ^ K := by
    have expand : (3 ^ K * 2 ^ V) ^ 4 = 3 ^ (4 * K) * 2 ^ (4 * V) := by ring
    rw [expand, pow_mul]
    calc 81 ^ K * 2 ^ (4 * V)
        ≥ 81 ^ K * 2 ^ (7 * K + 1) := Nat.mul_le_mul_left _ h2V
      _ = 2 * 10368 ^ K := h81_128
  
  have hUB : (3 ^ K * 2 ^ V) ^ 4 ≤ 10000 ^ K := by
    have h1 : (3 ^ K * 2 ^ V) ^ 4 ≤ (10 ^ K) ^ 4 := Nat.pow_le_pow_left hHbound 4
    have h2 : (10 ^ K) ^ 4 = 10000 ^ K := by
      rw [← pow_mul, show K * 4 = 4 * K from by ring, pow_mul]
      norm_num
    linarith
  
  have hcontra : 2 * 10368 ^ K ≤ 10000 ^ K := le_trans hLHS hUB
  have h_gt : 10368 ^ K > 10000 ^ K := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

end AssumedCollatz
