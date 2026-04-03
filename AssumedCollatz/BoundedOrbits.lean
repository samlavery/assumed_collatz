import Mathlib
import AssumedCollatz.Collatz

namespace AssumedCollatz

theorem bounded_orbit_has_repeat (n M : ℕ) (hbound : ∀ k : ℕ, collatzOrbit n k ≤ M) :
    ∃ i j : ℕ, i < j ∧ collatzOrbit n i = collatzOrbit n j := by
  by_contra! h
  exact absurd
    (Set.infinite_range_of_injective
      (fun i j hij => le_antisymm
        (not_lt.1 fun hi => h _ _ hi hij.symm)
        (not_lt.1 fun hj => h _ _ hj hij)))
    (Set.not_infinite.mpr <|
      Set.finite_iff_bddAbove.mpr ⟨M, by rintro x ⟨k, rfl⟩; exact hbound k⟩)

theorem bounded_of_not_divergent (n : ℕ) (hnd : ¬ Divergent n) :
    ∃ M : ℕ, ∀ k : ℕ, collatzOrbit n k ≤ M := by
  unfold Divergent at hnd
  push Not at hnd
  exact hnd

theorem cycle_from_repeat (n i j : ℕ) (hij : i < j)
    (hrep : collatzOrbit n i = collatzOrbit n j) :
    collatzOrbit (collatzOrbit n i) (j - i) = collatzOrbit n i := by
  rw [← collatzOrbit_add, Nat.add_sub_cancel' hij.le, hrep]

theorem nontrivial_cycle_of_cycle_gt1 (m P : ℕ) (hP : P ≥ 1)
    (hcycle : collatzOrbit m P = m) (hm_gt1 : m > 1) (hm_odd : m % 2 = 1) :
    NontrivialCycle m P :=
  ⟨hm_gt1, hm_odd, hP, hcycle⟩

theorem reaches_one_or_cycle_of_not_divergent (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1)
    (hnd : ¬ Divergent n) :
    (∃ k : ℕ, collatzOrbit n k = 1) ∨
    (∃ m P : ℕ, NontrivialCycle m P ∧ ∃ i : ℕ, collatzOrbit n i = m) := by
  obtain ⟨M, hM⟩ := bounded_of_not_divergent n hnd
  obtain ⟨i, j, hij, hrep⟩ := bounded_orbit_has_repeat n M hM
  set m := collatzOrbit n i
  set P := j - i
  have hcycle : collatzOrbit m P = m := cycle_from_repeat n i j hij hrep
  by_cases hm_gt1 : m > 1
  · exact Or.inr ⟨m, P,
      nontrivial_cycle_of_cycle_gt1 m P (Nat.sub_pos_of_lt hij) hcycle
        hm_gt1 (collatzOrbit_odd n hn_odd i),
      i, rfl⟩
  · exact Or.inl ⟨i, le_antisymm (le_of_not_gt hm_gt1) (collatzOrbit_pos n hn hn_odd i)⟩

theorem reaches_one_of_not_divergent_no_cycles (n : ℕ) (hn : n ≥ 1) (hn_odd : n % 2 = 1)
    (hnd : ¬ Divergent n)
    (hno_cycles : ∀ m P : ℕ, ¬ NontrivialCycle m P) :
    ∃ k : ℕ, collatzOrbit n k = 1 := by
  rcases reaches_one_or_cycle_of_not_divergent n hn hn_odd hnd with h | ⟨m, P, hcyc, _⟩
  · exact h
  · exact absurd hcyc (hno_cycles m P)

end AssumedCollatz
