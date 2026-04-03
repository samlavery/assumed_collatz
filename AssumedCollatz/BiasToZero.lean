import Mathlib

open scoped BigOperators
open Complex Finset ArithmeticFunction

noncomputable section

namespace AssumedCollatz

def twistedVonMangoldt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * χ n

def twistedChebyshev {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), twistedVonMangoldt χ n

def orbitBias {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  if N ≤ 1 then 0
  else
    (1 / Real.log N : ℂ) *
      ∑ n ∈ (range (N + 1)).filter (· ≥ 1),
        twistedVonMangoldt χ n * (n : ℂ)⁻¹

def spectralBiasTransform {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries (fun n => twistedVonMangoldt χ n) s

def spectralBiasTransformPartial {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), twistedVonMangoldt χ n * (n : ℂ) ^ (-s)

lemma twistedVonMangoldt_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    twistedVonMangoldt χ 0 = 0 := by
  simp [twistedVonMangoldt]

lemma twistedVonMangoldt_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    twistedVonMangoldt χ 1 = 0 := by
  simp [twistedVonMangoldt, vonMangoldt_apply_one]

lemma twistedVonMangoldt_prime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : Nat.Prime p) :
    twistedVonMangoldt χ p = (Real.log p : ℂ) * χ p := by
  simp [twistedVonMangoldt, vonMangoldt_apply_prime hp]

lemma twistedChebyshev_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    twistedChebyshev χ 0 = 0 := by
  simp [twistedChebyshev, twistedVonMangoldt_zero]

lemma spectralBiasTransform_at_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    spectralBiasTransform χ 1 =
      ∑' n, twistedVonMangoldt χ n * (n : ℂ)⁻¹ := by
  refine tsum_congr fun n => ?_
  unfold LSeries.term
  aesop

def IsPersistentBias {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ (f : ℕ → ℕ), StrictMono f ∧
    Filter.Tendsto (fun k => orbitBias χ (f k)) Filter.atTop (nhds c)

def dirichletLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ s

def IsZeroInCriticalStrip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : Prop :=
  dirichletLFunction χ s = 0 ∧ 0 < s.re ∧ s.re < 1

lemma dirichletLFunction_ne_zero_of_one_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 ≤ s.re) :
    dirichletLFunction χ s ≠ 0 := by
  simpa [dirichletLFunction] using
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

axiom no_zeros_implies_bias_decay {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hno_zeros : ∀ s : ℂ, 0 < s.re → s.re < 1 → dirichletLFunction χ s ≠ 0) :
    ¬ IsPersistentBias χ

theorem bias_persistence_implies_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1)
    (hbias : IsPersistentBias χ) :
    ∃ s : ℂ, IsZeroInCriticalStrip χ s := by
  by_contra hzero
  exact no_zeros_implies_bias_decay χ hχ
    (fun s hs₁ hs₂ hs₃ => hzero ⟨s, hs₃, hs₁, hs₂⟩) hbias

def biasSpectralWeight (ρ : ℂ) : ℝ :=
  if ρ = 0 then 0 else 1 / ‖ρ‖

lemma biasSpectralWeight_nonneg (ρ : ℂ) : 0 ≤ biasSpectralWeight ρ := by
  unfold biasSpectralWeight
  aesop

lemma biasSpectralWeight_critical_line {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hρ_ne : ρ ≠ 0) :
    1 / (|ρ.im| + 1) ≤ biasSpectralWeight ρ := by
  have h_norm_le : ‖ρ‖ ≤ |ρ.im| + 1 := by
    norm_num [Complex.normSq, Complex.norm_def, hρ]
    rw [Real.sqrt_le_left] <;> cases abs_cases ρ.im <;> nlinarith
  unfold biasSpectralWeight
  rw [if_neg hρ_ne, div_le_div_iff₀] <;> first | positivity | linarith

end AssumedCollatz

