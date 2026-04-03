





import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Real.Basic

namespace AssumedCollatz




def collatzOdd (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)


def collatzOrbit : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, k + 1 => collatzOdd (collatzOrbit n k)




noncomputable def avgPadicVal (n : ℕ) (K : ℕ) : ℝ := by
  let total : ℕ := (Finset.range K).sum fun i =>
    padicValNat 2 (3 * collatzOrbit n i + 1)
  exact (total : ℝ) / (K : ℝ)


def orbitValCount (n K k : ℕ) : ℕ :=
  (Finset.range K).sum (fun i =>
    if padicValNat 2 (3 * collatzOrbit n i + 1) ≥ k then 1 else 0)


def orbitDivCount (n K q : ℕ) : ℕ :=
  (Finset.range K).sum (fun i =>
    if q ∣ (3 * collatzOrbit n i + 1) then 1 else 0)


def CollatzConjecture : Prop :=
  ∀ n : ℕ, n ≥ 1 → n % 2 = 1 → ∃ k : ℕ, collatzOrbit n k = 1


def totalVal (n : ℕ) (K : ℕ) : ℕ :=
  (Finset.range K).sum fun i => padicValNat 2 (3 * collatzOrbit n i + 1)


def Divergent (n : ℕ) : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, collatzOrbit n k > M


def NontrivialCycle (n : ℕ) (K : ℕ) : Prop :=
  n > 1 ∧ n % 2 = 1 ∧ K ≥ 1 ∧ collatzOrbit n K = n

end AssumedCollatz
