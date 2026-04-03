








import AssumedCollatz.WeylBound
import Mathlib.Data.Nat.Totient

namespace AssumedCollatz


private theorem coprime_odd_two_pow (m : ℕ) (hm : m % 2 = 1) (k : ℕ) :
    Nat.Coprime m (2 ^ k) :=
  Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm))


theorem orbit_coprime_two_pow (n : ℕ) (hn_odd : n % 2 = 1) (k : ℕ) (i : ℕ) :
    Nat.Coprime (collatzOrbit n i) (2 ^ k) :=
  coprime_odd_two_pow _ (collatzOrbit_odd n hn_odd i) k



theorem orbitValCount_eq_divCount (n K k : ℕ) (_hk : k ≥ 1) :
    orbitValCount n K k = orbitDivCount n K (2 ^ k) := by
  simp only [orbitValCount, orbitDivCount]
  apply Finset.sum_congr rfl
  intro i _
  haveI : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  congr 1
  exact propext (ge_iff_le.trans (padicValNat_dvd_iff_le (by omega)).symm)


theorem coprime_three_two_pow (k : ℕ) : Nat.Coprime 3 (2 ^ k) :=
  Nat.Coprime.pow_right k (by decide)


theorem totient_two_pow (k : ℕ) (hk : k ≥ 1) :
    Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp



theorem orbit_density_of_equidistribution
    (hDivEq :
      ∀ (n : ℕ), n ≥ 3 → n % 2 = 1 →
        ∀ (q : ℕ), q ≥ 2 → Nat.Coprime 3 q →
          (∀ i, Nat.Coprime (collatzOrbit n i) q) →
            ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
              |(orbitDivCount n K q : ℝ) / K - 1 / (Nat.totient q : ℝ)| < ε)
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (k : ℕ) (hk : k ≥ 1) :
    ValuationDensityAt n k := by
  intro ε hε
  have hq : 2 ^ k ≥ 2 := by
    calc 2 ^ k ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hk
    _ = 2 := by norm_num
  obtain ⟨K₀, hK₀⟩ := hDivEq n hn hn_odd (2 ^ k) hq
    (coprime_three_two_pow k) (fun i => orbit_coprime_two_pow n hn_odd k i) ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  rw [totient_two_pow k hk] at h
  rw [orbitValCount_eq_divCount n K k hk]
  convert h using 2
  push_cast
  ring



theorem lowValuationDensityInput_of_charSum
    (hChar : CharSumCancellationInput) : LowValuationDensityInput := by
  intro n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact orbit_density_of_equidistribution (grh_orbit_div_equidist hChar) n hn hn_odd 2 (by omega)
  · exact orbit_density_of_equidistribution (grh_orbit_div_equidist hChar) n hn hn_odd 3 (by omega)
  · exact orbit_density_of_equidistribution (grh_orbit_div_equidist hChar) n hn hn_odd 4 (by omega)

end AssumedCollatz
