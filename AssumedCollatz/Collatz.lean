




import AssumedCollatz.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace AssumedCollatz




theorem padicVal_3n_add_1_pos (n : ℕ) (hn : n % 2 = 1) :
    padicValNat 2 (3 * n + 1) ≥ 1 := by
  have h3n1_ne : 3 * n + 1 ≠ 0 := by omega
  have h3n1_even : 2 ∣ (3 * n + 1) := by omega
  exact one_le_padicValNat_of_dvd h3n1_ne h3n1_even


theorem collatzOdd_one : collatzOdd 1 = 1 := by
  unfold collatzOdd
  norm_num
  rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, padicValNat.prime_pow]
  norm_num


theorem collatzOdd_pos (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1) :
    collatzOdd n ≥ 1 := by
  unfold collatzOdd
  have h3n1_pos : 3 * n + 1 ≥ 1 := by omega
  have hpow_dvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 :=
    pow_padicValNat_dvd
  have hpow_pos : 2 ^ padicValNat 2 (3 * n + 1) ≥ 1 :=
    Nat.one_le_pow _ 2 (by omega)
  exact Nat.div_pos (Nat.le_of_dvd h3n1_pos hpow_dvd) hpow_pos


theorem collatzOdd_odd (n : ℕ) (_hn : n ≥ 1) (hn_odd : n % 2 = 1) :
    collatzOdd n % 2 = 1 := by
  unfold collatzOdd
  set m := 3 * n + 1 with hm_def
  set v := padicValNat 2 m with hv_def
  have hm_ne : m ≠ 0 := by omega
  have hdvd : 2 ^ v ∣ m := pow_padicValNat_dvd
  have hndvd : ¬(2 ^ (v + 1) ∣ m) := by
    rw [padicValNat_dvd_iff_le hm_ne]
    omega
  have : ¬(2 ∣ m / 2 ^ v) := by
    intro h2
    exact hndvd (pow_succ 2 v ▸ Nat.mul_dvd_of_dvd_div hdvd h2)
  omega



@[simp]
theorem collatzOrbit_zero (n : ℕ) : collatzOrbit n 0 = n := rfl

@[simp]
theorem collatzOrbit_succ (n k : ℕ) :
    collatzOrbit n (k + 1) = collatzOdd (collatzOrbit n k) := rfl

theorem collatzOrbit_one (k : ℕ) : collatzOrbit 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, collatzOdd_one]

theorem collatzOrbit_add (n i j : ℕ) :
    collatzOrbit n (i + j) = collatzOrbit (collatzOrbit n i) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa [Nat.add_assoc, collatzOrbit_succ] using congrArg collatzOdd ih


theorem collatzOrbit_odd_and_pos (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1) (k : ℕ) :
    collatzOrbit n k % 2 = 1 ∧ collatzOrbit n k ≥ 1 := by
  induction k with
  | zero =>
    simp only [collatzOrbit_zero]
    exact ⟨hn_odd, hn⟩
  | succ k ih =>
    obtain ⟨ih_odd, ih_pos⟩ := ih
    simp only [collatzOrbit_succ]
    exact ⟨collatzOdd_odd (collatzOrbit n k) ih_pos ih_odd,
      collatzOdd_pos (collatzOrbit n k) ih_pos ih_odd⟩


theorem collatzOrbit_odd (n : ℕ) (hn_odd : n % 2 = 1) (k : ℕ) :
    collatzOrbit n k % 2 = 1 := by
  by_cases hn : n ≥ 1
  · exact (collatzOrbit_odd_and_pos n hn hn_odd k).1
  · omega


theorem collatzOrbit_pos (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1) (k : ℕ) :
    collatzOrbit n k ≥ 1 :=
  (collatzOrbit_odd_and_pos n hn hn_odd k).2


theorem collatzOdd_mul_pow (m : ℕ) :
    collatzOdd m * 2 ^ padicValNat 2 (3 * m + 1) = 3 * m + 1 := by
  unfold collatzOdd
  exact Nat.div_mul_cancel pow_padicValNat_dvd


theorem totalVal_succ (n K : ℕ) :
    totalVal n (K + 1) = totalVal n K + padicValNat 2 (3 * collatzOrbit n K + 1) := by
  simp [totalVal, Finset.sum_range_succ]



theorem orbit_identity_zero (n : ℕ) :
    (collatzOrbit n 0 : ℤ) * 2 ^ totalVal n 0 = 3 ^ 0 * n + 0 := by
  simp [totalVal]

end AssumedCollatz
