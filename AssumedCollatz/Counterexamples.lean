import AssumedCollatz.MagicPredictorBridge

namespace AssumedCollatz

theorem collatzOdd_three : collatzOdd 3 = 5 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold collatzOdd
  rw [show (3 * 3 + 1 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num]
  rw [padicValNat_mul_pow_left (p := 2) (q := 5) 1 1 (by decide : 2 ≠ 5)]
  norm_num

theorem collatzOdd_five : collatzOdd 5 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  unfold collatzOdd
  rw [show (3 * 5 + 1 : ℕ) = 2 ^ 4 by norm_num, padicValNat.prime_pow]
  norm_num

theorem collatzOrbit_three_two_eq_one : collatzOrbit 3 2 = 1 := by
  simp [collatzOrbit_succ, collatzOdd_three, collatzOdd_five]

theorem collatzOrbit_three_tail_eq_one (j : ℕ) : collatzOrbit 3 (j + 2) = 1 := by
  rw [show j + 2 = 2 + j by omega, collatzOrbit_add, collatzOrbit_three_two_eq_one,
    collatzOrbit_one]

theorem orbitResidueCount_one_mod4 (K : ℕ) : orbitResidueCount 1 K 4 (1 : ZMod 4) = K := by
  unfold orbitResidueCount
  simp [collatzOrbit_one]

theorem orbitResidueCount_one_mod8 (K : ℕ) : orbitResidueCount 1 K 8 (5 : ZMod 8) = 0 := by
  have hneq : (1 : ZMod 8) ≠ (5 : ZMod 8) := by decide
  unfold orbitResidueCount
  simp [collatzOrbit_one, hneq]

theorem orbitResidueCount_one_mod16 (K : ℕ) :
    orbitResidueCount 1 K 16 (5 : ZMod 16) = 0 := by
  have hneq : (1 : ZMod 16) ≠ (5 : ZMod 16) := by decide
  unfold orbitResidueCount
  simp [collatzOrbit_one, hneq]

theorem criticalResidueDiscrepancy_one (K : ℕ) :
    criticalResidueDiscrepancy 1 K = (7 : ℝ) * K / 8 := by
  have htot4 : Nat.totient 4 = 2 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 2) (by omega))
  have htot8 : Nat.totient 8 = 4 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 3) (by omega))
  have htot16 : Nat.totient 16 = 8 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 4) (by omega))
  rw [criticalResidueDiscrepancy, residueDiscrepancy, residueDiscrepancy, residueDiscrepancy]
  rw [orbitResidueCount_one_mod4, orbitResidueCount_one_mod8, orbitResidueCount_one_mod16,
    htot4, htot8, htot16]
  have h1 : 0 ≤ (K : ℝ) - (K : ℝ) / ((2 : ℕ) : ℝ) := by nlinarith
  rw [abs_of_nonneg h1]
  have h2 : |((0 : ℕ) : ℝ) - (K : ℝ) / ((4 : ℕ) : ℝ)| = (K : ℝ) / 4 := by
    have h2' : (((0 : ℕ) : ℝ) - (K : ℝ) / ((4 : ℕ) : ℝ)) ≤ 0 := by nlinarith
    rw [abs_of_nonpos h2']
    ring_nf
  have h3 : |((0 : ℕ) : ℝ) - (K : ℝ) / ((8 : ℕ) : ℝ)| = (K : ℝ) / 8 := by
    have h3' : (((0 : ℕ) : ℝ) - (K : ℝ) / ((8 : ℕ) : ℝ)) ≤ 0 := by nlinarith
    rw [abs_of_nonpos h3']
    ring_nf
  rw [h2, h3]
  ring_nf

theorem not_criticalResidueBoundedErrorAt_one : ¬ CriticalResidueBoundedErrorAt 1 := by
  intro hBound
  rcases hBound with ⟨C, hC_nonneg, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * C / 7)
  have hN1 : N + 1 ≥ 1 := by omega
  have hbound := hC (N + 1) hN1
  rw [criticalResidueDiscrepancy_one] at hbound
  have hgtN : C < (7 : ℝ) * N / 8 := by nlinarith
  have hNlt : (N : ℝ) < (((N + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.lt_succ_self N
  have hgtN1 : (7 : ℝ) * N / 8 < (7 : ℝ) * (((N + 1 : ℕ) : ℝ)) / 8 := by nlinarith
  have hltC : (7 : ℝ) * N / 8 < C := lt_of_lt_of_le hgtN1 hbound
  linarith

theorem criticalResidueBoundedErrorAt_of_tail (n j : ℕ)
    (hBound : CriticalResidueBoundedErrorAt n) :
    CriticalResidueBoundedErrorAt (collatzOrbit n j) := by
  rcases hBound with ⟨C, hC_nonneg, hC⟩
  have hprefix_nonneg : 0 ≤ criticalResidueDiscrepancy n j :=
    criticalResidueDiscrepancy_nonneg n j
  refine ⟨C + criticalResidueDiscrepancy n j, by linarith, ?_⟩
  intro K hK
  have htail := criticalResidueDiscrepancy_tail_le n j K
  have hfull := hC (j + K) (by omega)
  linarith

theorem not_criticalResidueBoundedErrorAt_of_reaches_one (n : ℕ)
    (hOne : ∃ j : ℕ, collatzOrbit n j = 1) :
    ¬ CriticalResidueBoundedErrorAt n := by
  intro hBound
  rcases hOne with ⟨j, hj⟩
  have hTail : CriticalResidueBoundedErrorAt (collatzOrbit n j) :=
    criticalResidueBoundedErrorAt_of_tail n j hBound
  exact not_criticalResidueBoundedErrorAt_one (by simpa [hj] using hTail)

theorem collatzOrbit_three_tail_reaches_one (j : ℕ) :
    ∃ k : ℕ, collatzOrbit (collatzOrbit 3 j) k = 1 := by
  refine ⟨2, ?_⟩
  simpa [Nat.add_comm] using collatzOrbit_three_tail_eq_one j

theorem not_EventualCriticalResidueBoundedErrorInput :
    ¬ EventualCriticalResidueBoundedErrorInput := by
  intro h
  obtain ⟨j, hj⟩ := h 3 (by omega) (by norm_num)
  exact not_criticalResidueBoundedErrorAt_of_reaches_one (collatzOrbit 3 j)
    (collatzOrbit_three_tail_reaches_one j) hj

end AssumedCollatz
