


















import AssumedCollatz.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace AssumedCollatz




def ValuationDensityAt (n k : ℕ) : Prop :=
  ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    |(orbitValCount n K k : ℝ) / K - 1 / (2 : ℝ) ^ (k - 1)| < ε



def LowValuationDensityInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ValuationDensityAt n 2 ∧ ValuationDensityAt n 3 ∧ ValuationDensityAt n 4



def MinCycleBound : Prop :=
  ∀ (n K : ℕ), n > 1 → n % 2 = 1 → collatzOrbit n K = n → K ≥ 186265759595698


def CharSumCancellationInput : Prop :=
  ∀ (n : ℕ), n ≥ 3 → n % 2 = 1 →
    ∀ (q : ℕ), q ≥ 2 →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
          ‖∑ i ∈ Finset.range K, χ ((collatzOrbit n i : ℕ) : ZMod q)‖ / (K : ℝ) < ε




noncomputable instance complex_hasEnoughRootsOfUnity (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

end AssumedCollatz
