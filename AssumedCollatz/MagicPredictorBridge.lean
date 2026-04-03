


















import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import AssumedCollatz.Main
import AssumedCollatz.Equidistribution

namespace AssumedCollatz

open Filter
open scoped Topology ArithmeticFunction





abbrev PrimeBalanceHypothesis : Prop :=
  RiemannHypothesis



def MagicPredictor : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 →
      (0 < s.re ∧ s.re < 1) → s.re = (1 / 2 : ℝ)


def PredictorContext : Prop :=
  PrimeBalanceHypothesis ∧ MagicPredictor



open Finset


noncomputable def orbitResidueCount (n K q : ℕ) [NeZero q] (r : ZMod q) : ℕ :=
  ((range K).filter (fun i => ((collatzOrbit n i : ℕ) : ZMod q) = r)).card




noncomputable def orbitResidueGeneratingPartial
    (n K q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) : ℝ :=
  ∑ i ∈ range K, (if ((collatzOrbit n i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ i




noncomputable def orbitResidueGenerating
    (n q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) : ℝ :=
  ∑' i : ℕ, (if ((collatzOrbit n i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ i




noncomputable def criticalResidueGenerating (n : ℕ) (x : ℝ) : ℝ :=
  orbitResidueGenerating n 4 (1 : ZMod 4) x +
    orbitResidueGenerating n 8 (5 : ZMod 8) x +
    orbitResidueGenerating n 16 (5 : ZMod 16) x


noncomputable def criticalResidueGeneratingPartial (n K : ℕ) (x : ℝ) : ℝ :=
  orbitResidueGeneratingPartial n K 4 (1 : ZMod 4) x +
    orbitResidueGeneratingPartial n K 8 (5 : ZMod 8) x +
    orbitResidueGeneratingPartial n K 16 (5 : ZMod 16) x



noncomputable def criticalResidueAbelMean (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x) * criticalResidueGenerating n x




noncomputable def orbitResidueDensityGenerating
    (n q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) : ℝ :=
  ∑' K : ℕ, ((orbitResidueCount n (K + 1) q r : ℝ) / (K + 1 : ℝ)) * x ^ K



noncomputable def criticalResidueDensityGenerating (n : ℕ) (x : ℝ) : ℝ :=
  orbitResidueDensityGenerating n 4 (1 : ZMod 4) x +
    orbitResidueDensityGenerating n 8 (5 : ZMod 8) x +
    orbitResidueDensityGenerating n 16 (5 : ZMod 16) x


noncomputable def criticalResidueDensityPrincipalPart (x : ℝ) : ℝ :=
  (7 / 8 : ℝ) * (1 - x)⁻¹


noncomputable def criticalResidueDensityCenteredGenerating (n : ℕ) (x : ℝ) : ℝ :=
  criticalResidueDensityGenerating n x - criticalResidueDensityPrincipalPart x


noncomputable def orbitResidueDensitySeq
    (n q : ℕ) [NeZero q] (r : ZMod q) (K : ℕ) : ℝ :=
  (orbitResidueCount n (K + 1) q r : ℝ) / (K + 1 : ℝ)




noncomputable def orbitResidueDensityDeltaSeq
    (n q : ℕ) [NeZero q] (r : ZMod q) : ℕ → ℝ
  | 0 => orbitResidueDensitySeq n q r 0
  | K + 1 => orbitResidueDensitySeq n q r (K + 1) - orbitResidueDensitySeq n q r K




noncomputable def orbitResidueDensityAbelMean
    (n q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) : ℝ :=
  ∑' K : ℕ, orbitResidueDensityDeltaSeq n q r K * x ^ K


noncomputable def criticalResidueDensityAbelMean (n : ℕ) (x : ℝ) : ℝ :=
  orbitResidueDensityAbelMean n 4 (1 : ZMod 4) x +
    orbitResidueDensityAbelMean n 8 (5 : ZMod 8) x +
    orbitResidueDensityAbelMean n 16 (5 : ZMod 16) x



noncomputable def criticalResidueCount (n K : ℕ) : ℕ :=
  orbitResidueCount n K 4 (1 : ZMod 4) +
    orbitResidueCount n K 8 (5 : ZMod 8) +
    orbitResidueCount n K 16 (5 : ZMod 16)





noncomputable def criticalResidueDensitySeq (n : ℕ) (K : ℕ) : ℝ :=
  (criticalResidueCount n (K + 1) : ℝ) / (K + 1 : ℝ)





noncomputable def residueLiftCount
    (B q : ℕ) [NeZero q] (r : ZMod q) : ℕ :=
  ((range (2 ^ B)).filter fun a => a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r).card




noncomputable def collatzResidueTransferCount
    (B q : ℕ) [NeZero q] (r s : ZMod q) : ℕ :=
  ((range (2 ^ B)).filter
    fun a => a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r ∧ ((collatzOdd a : ℕ) : ZMod q) = s).card



noncomputable def collatzResidueTransferApprox
    (B q : ℕ) [NeZero q] (f : ZMod q → ℝ) (r : ZMod q) : ℝ :=
  ∑ s : ZMod q, (collatzResidueTransferCount B q r s : ℝ) * f s




noncomputable def normalizedCollatzResidueTransferApprox
    (B q : ℕ) [NeZero q] (f : ZMod q → ℝ) (r : ZMod q) : ℝ :=
  if _h : residueLiftCount B q r = 0 then 0
  else collatzResidueTransferApprox B q f r / (residueLiftCount B q r : ℝ)

theorem sum_collatzResidueTransferCount_eq_residueLiftCount
    (B q : ℕ) [NeZero q] (r : ZMod q) :
    ∑ s : ZMod q, collatzResidueTransferCount B q r s = residueLiftCount B q r := by
  classical
  rw [residueLiftCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [collatzResidueTransferCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a ha
  by_cases hsrc : a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r
  · have hs :
      ∑ s : ZMod q,
        (if a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r ∧ ((collatzOdd a : ℕ) : ZMod q) = s
          then (1 : ℕ) else 0) = 1 := by
        simp [hsrc]
    simp [hsrc] at hs ⊢
  · have hs :
      ∑ s : ZMod q,
        (if a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r ∧ ((collatzOdd a : ℕ) : ZMod q) = s
          then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro s hs'
        by_cases h :
            a % 2 = 1 ∧ ((a : ℕ) : ZMod q) = r ∧ ((collatzOdd a : ℕ) : ZMod q) = s
        · exact (hsrc ⟨h.1, h.2.1⟩).elim
        · simp [h]
    simpa [hsrc] using hs

theorem collatzResidueTransferApprox_const
    (B q : ℕ) [NeZero q] (r : ZMod q) :
    collatzResidueTransferApprox B q (fun _ => (1 : ℝ)) r = residueLiftCount B q r := by
  simpa [collatzResidueTransferApprox] using
    congrArg (fun m : ℕ => (m : ℝ)) (sum_collatzResidueTransferCount_eq_residueLiftCount B q r)

theorem normalizedCollatzResidueTransferApprox_const
    (B q : ℕ) [NeZero q] (r : ZMod q)
    (h : residueLiftCount B q r ≠ 0) :
    normalizedCollatzResidueTransferApprox B q (fun _ => (1 : ℝ)) r = 1 := by
  rw [normalizedCollatzResidueTransferApprox, dif_neg h, collatzResidueTransferApprox_const]
  field_simp [h]


noncomputable def collatzResidueTransitionProbApprox
    (B q : ℕ) [NeZero q] (r s : ZMod q) : ℝ :=
  if _h : residueLiftCount B q r = 0 then 0
  else (collatzResidueTransferCount B q r s : ℝ) / (residueLiftCount B q r : ℝ)

theorem normalizedCollatzResidueTransferApprox_eq_sum_transitionProb
    (B q : ℕ) [NeZero q] (f : ZMod q → ℝ) (r : ZMod q) :
    normalizedCollatzResidueTransferApprox B q f r =
      ∑ s : ZMod q, collatzResidueTransitionProbApprox B q r s * f s := by
  by_cases h : residueLiftCount B q r = 0
  · simp [normalizedCollatzResidueTransferApprox, collatzResidueTransitionProbApprox, h]
  · rw [normalizedCollatzResidueTransferApprox, dif_neg h]
    calc
      (∑ s : ZMod q, (collatzResidueTransferCount B q r s : ℝ) * f s) /
          (residueLiftCount B q r : ℝ)
        = (∑ s : ZMod q, (collatzResidueTransferCount B q r s : ℝ) * f s) *
            (residueLiftCount B q r : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
      _ = ∑ s : ZMod q,
            ((collatzResidueTransferCount B q r s : ℝ) * f s) *
              (residueLiftCount B q r : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ = ∑ s : ZMod q, collatzResidueTransitionProbApprox B q r s * f s := by
            refine Finset.sum_congr rfl ?_
            intro s hs
            rw [collatzResidueTransitionProbApprox, dif_neg h, div_eq_mul_inv]
            ring

theorem sum_collatzResidueTransitionProbApprox
    (B q : ℕ) [NeZero q] (r : ZMod q) :
    ∑ s : ZMod q, collatzResidueTransitionProbApprox B q r s =
      if residueLiftCount B q r = 0 then 0 else 1 := by
  by_cases h : residueLiftCount B q r = 0
  · simp [collatzResidueTransitionProbApprox, h]
  · suffices
        ∑ s : ZMod q,
          (collatzResidueTransferCount B q r s : ℝ) / (residueLiftCount B q r : ℝ) = 1 by
      simpa [collatzResidueTransitionProbApprox, h] using this
    have hsum := congrArg (fun x : ℕ => (x : ℝ))
      (sum_collatzResidueTransferCount_eq_residueLiftCount B q r)
    have hcount :
        ∑ s : ZMod q, (collatzResidueTransferCount B q r s : ℝ) =
          (residueLiftCount B q r : ℝ) := by
      simpa using hsum
    calc
      ∑ s : ZMod q,
          (collatzResidueTransferCount B q r s : ℝ) / (residueLiftCount B q r : ℝ)
        = ∑ s : ZMod q,
            (collatzResidueTransferCount B q r s : ℝ) *
              (residueLiftCount B q r : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl ?_
            intro s hs
            rw [div_eq_mul_inv]
      _ = (∑ s : ZMod q, (collatzResidueTransferCount B q r s : ℝ)) *
            (residueLiftCount B q r : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
      _ = (residueLiftCount B q r : ℝ) * (residueLiftCount B q r : ℝ)⁻¹ := by
            rw [hcount]
      _ = 1 := by
            field_simp [h]




def oddResidueMod16 (i : Fin 8) : ZMod 16 :=
  ((2 * (i : ℕ) + 1 : ℕ) : ZMod 16)



def criticalResidueWeightMod16 (i : Fin 8) : ℚ :=
  match (i : ℕ) with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | _ => 0



def mod16TransitionTarget (i j : Fin 8) : ℚ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 | 0, 2 | 0, 4 | 0, 6 => 1 / 4
  | 1, 2 | 1, 6 => 1 / 2
  | 2, _ => 1 / 8
  | 3, 1 | 3, 5 => 1 / 2
  | 4, 1 | 4, 3 | 4, 5 | 4, 7 => 1 / 4
  | 5, 0 | 5, 4 => 1 / 2
  | 6, _ => 1 / 8
  | 7, 3 | 7, 7 => 1 / 2
  | _, _ => 0


def mod16TransitionTargetSupport (i j : Fin 8) : Bool :=
  decide (mod16TransitionTarget i j ≠ 0)



def Mod16Reachb : ℕ → Fin 8 → Fin 8 → Bool
  | 0, i, j => decide (i = j)
  | n + 1, i, j => (List.finRange 8).any fun k =>
      mod16TransitionTargetSupport i k && Mod16Reachb n k j

def Mod16Reach (n : ℕ) (i j : Fin 8) : Prop :=
  Mod16Reachb n i j = true

theorem mod16TransitionTarget_row_sum (i : Fin 8) :
    ∑ j : Fin 8, mod16TransitionTarget i j = 1 := by
  fin_cases i <;> native_decide

theorem mod16TransitionTarget_col_sum (j : Fin 8) :
    ∑ i : Fin 8, mod16TransitionTarget i j = 1 := by
  fin_cases j <;> native_decide

theorem mod16TransitionTarget_uniform_stationary (j : Fin 8) :
    ∑ i : Fin 8, ((1 / 8 : ℚ) * mod16TransitionTarget i j) = (1 / 8 : ℚ) := by
  rw [← Finset.mul_sum, mod16TransitionTarget_col_sum]
  norm_num

theorem sum_criticalResidueWeightMod16 :
    ∑ i : Fin 8, criticalResidueWeightMod16 i = 7 := by
  native_decide

theorem criticalResidueWeightMod16_uniform_average :
    ∑ i : Fin 8, ((1 / 8 : ℚ) * criticalResidueWeightMod16 i) = (7 / 8 : ℚ) := by
  rw [← Finset.mul_sum, sum_criticalResidueWeightMod16]
  norm_num




theorem mod16TransitionTarget_reaches_every_state_in_three_steps
    (i j : Fin 8) : Mod16Reachb 3 i j = true := by
  fin_cases i <;> fin_cases j <;> native_decide




theorem mod16TransitionTarget_not_aligned_to_cycle (i : Fin 8) :
    Nat.Coprime 3 4 ∧ Mod16Reachb 3 i i = true ∧ Mod16Reachb 4 i i = true := by
  constructor
  · norm_num
  · refine ⟨mod16TransitionTarget_reaches_every_state_in_three_steps i i, ?_⟩
    fin_cases i <;> native_decide




def Mod16ClosedClass (S : Finset (Fin 8)) : Prop :=
  ∀ ⦃i j : Fin 8⦄, i ∈ S → mod16TransitionTargetSupport i j = true → j ∈ S

theorem mem_of_mod16Reachb_of_closed {S : Finset (Fin 8)}
    (hclosed : Mod16ClosedClass S)
    {i j : Fin 8} (hi : i ∈ S) :
    ∀ {n : ℕ}, Mod16Reachb n i j = true → j ∈ S := by
  intro n
  induction n generalizing i with
  | zero =>
      intro hreach
      simp [Mod16Reachb] at hreach
      simpa [hreach] using hi
  | succ n ih =>
      intro hreach
      change
        (List.finRange 8).any
            (fun k => mod16TransitionTargetSupport i k && Mod16Reachb n k j) = true at hreach
      have hreach' :
          ∃ k : Fin 8, mod16TransitionTargetSupport i k = true ∧ Mod16Reachb n k j = true := by
        simpa using hreach
      rcases hreach' with ⟨k, hkedge, hreachk⟩
      exact ih (hclosed hi hkedge) hreachk




theorem mod16TransitionTarget_no_proper_closed_class
    (S : Finset (Fin 8)) (hne : S.Nonempty) (hclosed : Mod16ClosedClass S) :
    S = Finset.univ := by
  ext j
  constructor
  · intro hj
    simp
  · intro hj
    rcases hne with ⟨i, hi⟩
    exact mem_of_mod16Reachb_of_closed hclosed hi
      (mod16TransitionTarget_reaches_every_state_in_three_steps i j)

theorem mod16TransitionTarget_no_cycle_aligned_exceptional_support :
    ¬ ∃ S : Finset (Fin 8), S.Nonempty ∧ S ≠ Finset.univ ∧ Mod16ClosedClass S := by
  intro h
  rcases h with ⟨S, hne, hproper, hclosed⟩
  exact hproper (mod16TransitionTarget_no_proper_closed_class S hne hclosed)



noncomputable def mod16TransitionProbApprox (B : ℕ) (i j : Fin 8) : ℝ :=
  collatzResidueTransitionProbApprox B 16 (oddResidueMod16 i) (oddResidueMod16 j)





def Mod16TransitionConvergenceInput : Prop :=
  ∀ i j : Fin 8, ∀ ε > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀,
    |mod16TransitionProbApprox B i j - (mod16TransitionTarget i j : ℝ)| < ε



def Mod16ClosedClassProbApprox (B : ℕ) (S : Finset (Fin 8)) : Prop :=
  ∀ ⦃i j : Fin 8⦄, i ∈ S → 0 < mod16TransitionProbApprox B i j → j ∈ S



def Mod16TargetEdgesPresentAt (B : ℕ) : Prop :=
  ∀ i j : Fin 8, mod16TransitionTargetSupport i j = true → 0 < mod16TransitionProbApprox B i j

theorem mod16TransitionTarget_pos_of_support
    (i j : Fin 8) (hsupp : mod16TransitionTargetSupport i j = true) :
    0 < (mod16TransitionTarget i j : ℝ) := by
  have hne : mod16TransitionTarget i j ≠ 0 := by
    simpa [mod16TransitionTargetSupport] using hsupp
  fin_cases i <;> fin_cases j <;> simp [mod16TransitionTarget] at hne ⊢

theorem pos_of_abs_sub_lt {x t : ℝ} (ht : 0 < t) (hxt : |x - t| < t) : 0 < x := by
  have ht' : 0 < t := ht
  have hleft : -t < x - t := (abs_lt.mp hxt).1
  linarith

theorem mod16TransitionConvergenceInput_edge_eventually_positive
    (hconv : Mod16TransitionConvergenceInput)
    {i j : Fin 8} (hsupp : mod16TransitionTargetSupport i j = true) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, 0 < mod16TransitionProbApprox B i j := by
  have htarget : 0 < (mod16TransitionTarget i j : ℝ) :=
    mod16TransitionTarget_pos_of_support i j hsupp
  obtain ⟨B₀, hB₀⟩ := hconv i j ((mod16TransitionTarget i j : ℝ) / 2) (by linarith)
  refine ⟨B₀, ?_⟩
  intro B hB
  have hclose := hB₀ B hB
  have hsmall :
      |mod16TransitionProbApprox B i j - (mod16TransitionTarget i j : ℝ)| <
        (mod16TransitionTarget i j : ℝ) := by
    linarith
  exact pos_of_abs_sub_lt htarget hsmall

theorem mod16TargetEdgesPresentAt_no_proper_closed_class
    {B : ℕ} (hpresent : Mod16TargetEdgesPresentAt B)
    (S : Finset (Fin 8)) (hne : S.Nonempty) (hclosed : Mod16ClosedClassProbApprox B S) :
    S = Finset.univ := by
  apply mod16TransitionTarget_no_proper_closed_class S hne
  intro i j hi hsupp
  exact hclosed hi (hpresent i j hsupp)

theorem mod16TargetEdgesPresentAt_no_cycle_aligned_exceptional_support
    {B : ℕ} (hpresent : Mod16TargetEdgesPresentAt B) :
    ¬ ∃ S : Finset (Fin 8), S.Nonempty ∧ S ≠ Finset.univ ∧ Mod16ClosedClassProbApprox B S := by
  intro h
  rcases h with ⟨S, hne, hproper, hclosed⟩
  exact hproper (mod16TargetEdgesPresentAt_no_proper_closed_class hpresent S hne hclosed)




def mod16EdgeWitness (i j : Fin 8) : ℕ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => 1
  | 0, 2 => 49
  | 0, 4 => 33
  | 0, 6 => 17
  | 1, 2 => 3
  | 1, 6 => 19
  | 2, 0 => 5
  | 2, 1 => 101
  | 2, 2 => 53
  | 2, 3 => 37
  | 2, 4 => 133
  | 2, 5 => 117
  | 2, 6 => 69
  | 2, 7 => 165
  | 3, 1 => 23
  | 3, 5 => 7
  | 4, 1 => 25
  | 4, 3 => 9
  | 4, 5 => 57
  | 4, 7 => 41
  | 5, 0 => 11
  | 5, 4 => 27
  | 6, 0 => 45
  | 6, 1 => 93
  | 6, 2 => 13
  | 6, 3 => 61
  | 6, 4 => 109
  | 6, 5 => 29
  | 6, 6 => 77
  | 6, 7 => 125
  | 7, 3 => 15
  | 7, 7 => 31
  | _, _ => 0

theorem mod16TransitionProbApprox_pos_of_witness
    {B a : ℕ} {i j : Fin 8}
    (haB : a < 2 ^ B)
    (haodd : a % 2 = 1)
    (hsrc : ((a : ℕ) : ZMod 16) = oddResidueMod16 i)
    (htgt : ((collatzOdd a : ℕ) : ZMod 16) = oddResidueMod16 j) :
    0 < mod16TransitionProbApprox B i j := by
  have hlift : 0 < residueLiftCount B 16 (oddResidueMod16 i) := by
    rw [residueLiftCount]
    refine Finset.card_pos.mpr ?_
    refine ⟨a, ?_⟩
    simp [haB, haodd, hsrc]
  have hcount : 0 < collatzResidueTransferCount B 16 (oddResidueMod16 i) (oddResidueMod16 j) := by
    rw [collatzResidueTransferCount]
    refine Finset.card_pos.mpr ?_
    refine ⟨a, ?_⟩
    simp [haB, haodd, hsrc, htgt]
  rw [mod16TransitionProbApprox, collatzResidueTransitionProbApprox, dif_neg (Nat.ne_of_gt hlift)]
  exact div_pos (by exact_mod_cast hcount) (by exact_mod_cast hlift)

theorem mod16EdgeWitness_lt_pow_of_support
    (i j : Fin 8) (hsupp : mod16TransitionTargetSupport i j = true) :
    mod16EdgeWitness i j < 2 ^ 8 := by
  fin_cases i <;> fin_cases j <;>
    simp [mod16TransitionTargetSupport, mod16TransitionTarget] at hsupp <;> native_decide

theorem mod16EdgeWitness_odd_of_support
    (i j : Fin 8) (hsupp : mod16TransitionTargetSupport i j = true) :
    mod16EdgeWitness i j % 2 = 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [mod16TransitionTargetSupport, mod16TransitionTarget] at hsupp <;> native_decide

theorem mod16EdgeWitness_source_of_support
    (i j : Fin 8) (hsupp : mod16TransitionTargetSupport i j = true) :
    (((mod16EdgeWitness i j : ℕ) : ZMod 16)) = oddResidueMod16 i := by
  fin_cases i <;> fin_cases j <;>
    simp [mod16TransitionTargetSupport, mod16TransitionTarget] at hsupp <;> native_decide

theorem mod16EdgeWitness_target_of_support
    (i j : Fin 8) (hsupp : mod16TransitionTargetSupport i j = true) :
    (((collatzOdd (mod16EdgeWitness i j) : ℕ) : ZMod 16)) = oddResidueMod16 j := by
  fin_cases i <;> fin_cases j <;>
    simp [mod16TransitionTargetSupport, mod16TransitionTarget] at hsupp <;> native_decide





theorem mod16TargetEdgesPresentAt_of_large_precision
    {B : ℕ} (hB : 8 ≤ B) : Mod16TargetEdgesPresentAt B := by
  intro i j hsupp
  have hw8 : mod16EdgeWitness i j < 2 ^ 8 :=
    mod16EdgeWitness_lt_pow_of_support i j hsupp
  have hwB : mod16EdgeWitness i j < 2 ^ B := by
    exact lt_of_lt_of_le hw8 (Nat.pow_le_pow_right (by decide) hB)
  exact mod16TransitionProbApprox_pos_of_witness
    hwB
    (mod16EdgeWitness_odd_of_support i j hsupp)
    (mod16EdgeWitness_source_of_support i j hsupp)
    (mod16EdgeWitness_target_of_support i j hsupp)

theorem mod16TargetEdgesPresentAt_no_cycle_aligned_exceptional_support_of_large_precision
    {B : ℕ} (hB : 8 ≤ B) :
    ¬ ∃ S : Finset (Fin 8), S.Nonempty ∧ S ≠ Finset.univ ∧ Mod16ClosedClassProbApprox B S := by
  exact mod16TargetEdgesPresentAt_no_cycle_aligned_exceptional_support
    (mod16TargetEdgesPresentAt_of_large_precision hB)





theorem exceptionalSupport_nonperiodic_mod16_of_large_precision
    {B : ℕ} (hB : 8 ≤ B) :
    ¬ ∃ S : Finset (Fin 8), S.Nonempty ∧ S ≠ Finset.univ ∧ Mod16ClosedClassProbApprox B S :=
  mod16TargetEdgesPresentAt_no_cycle_aligned_exceptional_support_of_large_precision hB


def ResidueDensityAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    |(orbitResidueCount n K q r : ℝ) / K - 1 / (Nat.totient q : ℝ)| < ε


def ResidueSqrtErrorAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    |(orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| ≤ C * Real.sqrt K


noncomputable def residueDiscrepancy (n K q : ℕ) [NeZero q] (r : ZMod q) : ℝ :=
  |(orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)|



def ResidueExceptionalErrorAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ K ≥ 1, 0 ≤ err K ∧
      residueDiscrepancy n K q r ≤ err K) ∧
    (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, err K ≤ ε * K)



def MacroscopicExceptionalSetAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K₀ : ℕ, ∃ K ≥ K₀, c * (K : ℝ) ≤ residueDiscrepancy n K q r




def LowResidueEquidistributionInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ResidueDensityAt n 4 (1 : ZMod 4) ∧
    ResidueDensityAt n 8 (5 : ZMod 8) ∧
    ResidueDensityAt n 16 (5 : ZMod 16)




def LowResidueSqrtErrorInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ResidueSqrtErrorAt n 4 (1 : ZMod 4) ∧
    ResidueSqrtErrorAt n 8 (5 : ZMod 8) ∧
    ResidueSqrtErrorAt n 16 (5 : ZMod 16)




def LowResidueExceptionalErrorInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ResidueExceptionalErrorAt n 4 (1 : ZMod 4) ∧
    ResidueExceptionalErrorAt n 8 (5 : ZMod 8) ∧
    ResidueExceptionalErrorAt n 16 (5 : ZMod 16)



def EventualLowValuationDensityInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ∃ j : ℕ,
      ValuationDensityAt (collatzOrbit n j) 2 ∧
      ValuationDensityAt (collatzOrbit n j) 3 ∧
      ValuationDensityAt (collatzOrbit n j) 4




def CriticalResidueDensityAbelInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    Tendsto (criticalResidueDensityAbelMean n) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ))





def CriticalResidueDensityPoleInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ∃ E : ℝ → ℝ,
      Tendsto (fun x : ℝ => (1 - x) * E x) (𝓝[<] 1) (𝓝 0) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        criticalResidueDensityGenerating n x =
          (7 / 8 : ℝ) * (1 - x)⁻¹ + E x





abbrev CriticalResidueDynamicalSeriesInput : Prop :=
  CriticalResidueDensityPoleInput




noncomputable def orbitVonMangoldtTotal (n K : ℕ) : ℝ :=
  ∑ i ∈ range K, Λ (collatzOrbit n i)



noncomputable def orbitVonMangoldtResidueSum (n K q : ℕ) [NeZero q] (r : ZMod q) : ℝ :=
  ∑ i ∈ range K, if ((collatzOrbit n i : ℕ) : ZMod q) = r then Λ (collatzOrbit n i) else 0


def ResidueVonMangoldtSqrtErrorAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt K


def OrbitVonMangoldtTotalSqrtErrorAt (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    |orbitVonMangoldtTotal n K - K| ≤ C * Real.sqrt K




def OrbitVonMangoldtTotalErrorAt (n : ℕ) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ K ≥ 1, 0 ≤ err K ∧ |orbitVonMangoldtTotal n K - K| ≤ err K) ∧
    (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, err K ≤ ε * K)




def ResidueVonMangoldtErrorAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ K ≥ 1, 0 ≤ err K ∧
      |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        err K) ∧
    (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, err K ≤ ε * K)



def ResidueVonMangoldtDeweightingAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ K ≥ 1, 0 ≤ err K ∧
      |orbitVonMangoldtResidueSum n K q r - orbitResidueCount n K q r| ≤ err K) ∧
    (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, err K ≤ ε * K)


def ResidueVonMangoldtDeweightingSqrtErrorAt (n q : ℕ) [NeZero q] (r : ZMod q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    |orbitVonMangoldtResidueSum n K q r - orbitResidueCount n K q r| ≤ C * Real.sqrt K





def OrbitCenteredVonMangoldtCharSqrtBoundAt (n q : ℕ) : Prop :=
  ∀ χ : DirichletCharacter ℂ q,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
      ‖∑ i ∈ range K,
          ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ ≤ C * Real.sqrt K




def OrbitVonMangoldtCharSqrtBoundAt (n q : ℕ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
      ‖∑ i ∈ range K,
          (((Λ (collatzOrbit n i) : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q)) )‖ ≤ C * Real.sqrt K





def LowResidueVonMangoldtBridgeInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitVonMangoldtTotalErrorAt n ∧
      (ResidueVonMangoldtErrorAt n 4 (1 : ZMod 4) ∧
        ResidueVonMangoldtDeweightingAt n 4 (1 : ZMod 4)) ∧
      (ResidueVonMangoldtErrorAt n 8 (5 : ZMod 8) ∧
        ResidueVonMangoldtDeweightingAt n 8 (5 : ZMod 8)) ∧
      (ResidueVonMangoldtErrorAt n 16 (5 : ZMod 16) ∧
        ResidueVonMangoldtDeweightingAt n 16 (5 : ZMod 16))




def LowModulusCenteredVonMangoldtSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitCenteredVonMangoldtCharSqrtBoundAt n 4 ∧
    OrbitCenteredVonMangoldtCharSqrtBoundAt n 8 ∧
    OrbitCenteredVonMangoldtCharSqrtBoundAt n 16




noncomputable def orbitResidueFourierRemainder
    (n K q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : ℂ :=
  by
    classical
    exact
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1),
        χ (↑(u⁻¹) : ZMod q) *
          ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))



def OrbitResidueFourierSqrtBoundAt
    (n q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    ‖orbitResidueFourierRemainder n K q u‖ ≤ C * Real.sqrt K



def LowModulusCriticalFourierSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitResidueFourierSqrtBoundAt n 4 (1 : (ZMod 4)ˣ) ∧
    OrbitResidueFourierSqrtBoundAt n 8
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) ∧
    OrbitResidueFourierSqrtBoundAt n 16
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16))



noncomputable def orbitCenteredResidueFourierRemainder
    (n K q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : ℂ :=
  by
    classical
    exact
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1),
        χ (↑(u⁻¹) : ZMod q) *
          ∑ i ∈ range K,
            ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
              χ (((collatzOrbit n i : ℕ) : ZMod q))))



def OrbitCenteredResidueFourierSqrtBoundAt
    (n q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    ‖orbitCenteredResidueFourierRemainder n K q u‖ ≤ C * Real.sqrt K


noncomputable def orbitResidueDensityFourierCoeff
    (n K q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : ℂ :=
  orbitResidueFourierRemainder n (K + 1) q u / (K + 1 : ℂ)


noncomputable def orbitResidueDensityFourierGenerating
    (n q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (x : ℝ) : ℂ :=
  ∑' K : ℕ, orbitResidueDensityFourierCoeff n K q u * (x : ℂ) ^ K




def LowModulusCriticalCenteredFourierSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitVonMangoldtTotalSqrtErrorAt n ∧
    OrbitCenteredResidueFourierSqrtBoundAt n 4 (1 : (ZMod 4)ˣ) ∧
    OrbitCenteredResidueFourierSqrtBoundAt n 8
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) ∧
    OrbitCenteredResidueFourierSqrtBoundAt n 16
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16))



noncomputable def criticalResidueDiscrepancy (n K : ℕ) : ℝ :=
  residueDiscrepancy n K 4 (1 : ZMod 4) +
    residueDiscrepancy n K 8 (5 : ZMod 8) +
    residueDiscrepancy n K 16 (5 : ZMod 16)



noncomputable def criticalVonMangoldtDeweightingDiscrepancy (n K : ℕ) : ℝ :=
  |orbitVonMangoldtResidueSum n K 4 (1 : ZMod 4) -
      (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ)| +
    |orbitVonMangoldtResidueSum n K 8 (5 : ZMod 8) -
      (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ)| +
    |orbitVonMangoldtResidueSum n K 16 (5 : ZMod 16) -
      (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ)|


def CriticalResidueSqrtErrorAt (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    criticalResidueDiscrepancy n K ≤ C * Real.sqrt K




def CriticalResidueBoundedErrorAt (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    criticalResidueDiscrepancy n K ≤ C


def CriticalVonMangoldtDeweightingSqrtErrorAt (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
    criticalVonMangoldtDeweightingDiscrepancy n K ≤ C * Real.sqrt K



def CriticalCountSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitVonMangoldtTotalSqrtErrorAt n ∧
    CriticalResidueSqrtErrorAt n ∧
    CriticalVonMangoldtDeweightingSqrtErrorAt n



def CriticalResidueSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → CriticalResidueSqrtErrorAt n



def EventualCriticalResidueSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ∃ j : ℕ, CriticalResidueSqrtErrorAt (collatzOrbit n j)




def EventualCriticalResidueBoundedErrorInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    ∃ j : ℕ, CriticalResidueBoundedErrorAt (collatzOrbit n j)



def MacroscopicCriticalExceptionalSet (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ K₀ : ℕ, ∃ K ≥ K₀, c * (K : ℝ) ≤ criticalResidueDiscrepancy n K




def DivisibilityDensityAt (n q : ℕ) : Prop :=
  ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    |(orbitDivCount n K q : ℝ) / K - 1 / (Nat.totient q : ℝ)| < ε



def LowDivisibilityDensityInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    DivisibilityDensityAt n 4 ∧ DivisibilityDensityAt n 8 ∧ DivisibilityDensityAt n 16





def PredictorDivisibilityConsequences : Prop :=
  PredictorContext → LowDivisibilityDensityInput



theorem divisibilityDensityAt_of_residueDensity
    (n q : ℕ) [NeZero q] (h3 : Nat.Coprime 3 q)
    (r : ZMod q) (hr : r = -((3 : ℕ) : ZMod q)⁻¹)
    (hRes : ResidueDensityAt n q r) :
    DivisibilityDensityAt n q := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hRes ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  rw [orbitDivCount_eq_filter n K q h3]
  simpa [orbitResidueCount, hr] using h



theorem lowDivisibilityDensityInput_of_residueEquidistributionInput
    (hRes : LowResidueEquidistributionInput) : LowDivisibilityDensityInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hRes n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact divisibilityDensityAt_of_residueDensity n 4 (by decide) 1 (by decide) h4
  · exact divisibilityDensityAt_of_residueDensity n 8 (by decide) 5 (by decide) h8
  · exact divisibilityDensityAt_of_residueDensity n 16 (by decide) 5 (by decide) h16


theorem valuationDensityAt_of_twoPowDivisibility
    (n : ℕ) (k : ℕ) (hk : k ≥ 1)
    (hDiv : DivisibilityDensityAt n (2 ^ k)) :
    ValuationDensityAt n k := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hDiv ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  rw [totient_two_pow k hk] at h
  rw [orbitValCount_eq_divCount n K k hk]
  convert h using 2
  push_cast
  ring



theorem lowValuationDensityInput_of_divisibilityInput
    (hDiv : LowDivisibilityDensityInput) : LowValuationDensityInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hDiv n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · simpa using valuationDensityAt_of_twoPowDivisibility n 2 (by omega) h4
  · simpa using valuationDensityAt_of_twoPowDivisibility n 3 (by omega) h8
  · simpa using valuationDensityAt_of_twoPowDivisibility n 4 (by omega) h16



theorem lowValuationDensityInput_of_residueEquidistributionInput
    (hRes : LowResidueEquidistributionInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_divisibilityInput
    (lowDivisibilityDensityInput_of_residueEquidistributionInput hRes)


theorem orbitValCount_eq_residueCount_2
    (n K : ℕ) (_hn_odd : n % 2 = 1) :
    orbitValCount n K 2 = orbitResidueCount n K 4 (1 : ZMod 4) := by
  rw [orbitValCount_eq_divCount n K 2 (by omega)]
  norm_num
  rw [orbitDivCount_eq_filter n K 4 (by decide)]
  have hr : (-((3 : ℕ) : ZMod 4)⁻¹ : ZMod 4) = (1 : ZMod 4) := by decide
  unfold orbitResidueCount
  simpa [hr] using congrArg Finset.card (Finset.filter_congr (by
    intro i hi
    constructor <;> intro h <;> simpa [hr] using h))


theorem orbitValCount_eq_residueCount_3
    (n K : ℕ) (_hn_odd : n % 2 = 1) :
    orbitValCount n K 3 = orbitResidueCount n K 8 (5 : ZMod 8) := by
  rw [orbitValCount_eq_divCount n K 3 (by omega)]
  norm_num
  rw [orbitDivCount_eq_filter n K 8 (by decide)]
  have hr : (-((3 : ℕ) : ZMod 8)⁻¹ : ZMod 8) = (5 : ZMod 8) := by decide
  unfold orbitResidueCount
  simpa [hr] using congrArg Finset.card (Finset.filter_congr (by
    intro i hi
    constructor <;> intro h <;> simpa [hr] using h))


theorem orbitValCount_eq_residueCount_4
    (n K : ℕ) (_hn_odd : n % 2 = 1) :
    orbitValCount n K 4 = orbitResidueCount n K 16 (5 : ZMod 16) := by
  rw [orbitValCount_eq_divCount n K 4 (by omega)]
  norm_num
  rw [orbitDivCount_eq_filter n K 16 (by decide)]
  have hr : (-((3 : ℕ) : ZMod 16)⁻¹ : ZMod 16) = (5 : ZMod 16) := by decide
  unfold orbitResidueCount
  simpa [hr] using congrArg Finset.card (Finset.filter_congr (by
    intro i hi
    constructor <;> intro h <;> simpa [hr] using h))



theorem residueDensityAt_of_sqrtError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueSqrtErrorAt n q r) :
    ResidueDensityAt n q r := by
  intro ε hε
  obtain ⟨C, hC_nonneg, hCbound⟩ := hErr
  let N : ℕ := Nat.ceil (C / ε) + 1
  refine ⟨N ^ 2, fun K hK => ?_⟩
  have hN_pos_nat : 0 < N := by
    simp [N]
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have hbound := hCbound K (le_trans (by simpa using pow_pos hN_pos_nat 2) hK)
  have hN_lt : C / ε < (N : ℝ) := by
    have hle : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
    have hlt' : (Nat.ceil (C / ε) : ℝ) < N := by
      simp [N]
    linarith
  have hKNsq : ((N : ℝ) ^ 2) ≤ K := by
    exact_mod_cast hK
  have hN_le_sqrtK : (N : ℝ) ≤ Real.sqrt K := by
    rw [Real.le_sqrt (show (0 : ℝ) ≤ N by positivity) (show (0 : ℝ) ≤ K by positivity)]
    exact hKNsq
  have hC_lt_epsN : C < ε * (N : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_lt
  have hC_lt_eps_sqrtK : C < ε * Real.sqrt K := by
    exact lt_of_lt_of_le hC_lt_epsN (by gcongr)
  have hmain : residueDiscrepancy n K q r < ε * K := by
    calc
      residueDiscrepancy n K q r
          ≤ C * Real.sqrt K := hbound
      _ < (ε * Real.sqrt K) * Real.sqrt K := by
          gcongr
      _ = ε * K := by
          rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]
  have h_eq :
      |(orbitResidueCount n K q r : ℝ) / K - 1 / (Nat.totient q : ℝ)| =
        residueDiscrepancy n K q r / K := by
    unfold residueDiscrepancy
    have hfield :
        (orbitResidueCount n K q r : ℝ) / K - 1 / (Nat.totient q : ℝ) =
          ((orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)) / K := by
      field_simp [hK_ne]
    rw [hfield, abs_div, abs_of_pos hK_pos]
  rw [h_eq]
  exact (div_lt_iff₀ hK_pos).2 hmain



theorem residueExceptionalErrorAt_of_sqrtError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueSqrtErrorAt n q r) :
    ResidueExceptionalErrorAt n q r := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hErr
  refine ⟨fun K => C * Real.sqrt K, ?_, ?_⟩
  · intro K hK
    refine ⟨?_, ?_⟩
    · positivity
    · simpa using hCbound K hK
  · intro ε hε
    let N : ℕ := Nat.ceil (C / ε) + 1
    refine ⟨N ^ 2, fun K hK => ?_⟩
    have hN_pos_nat : 0 < N := by
      simp [N]
    have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
    have hN_lt : C / ε < (N : ℝ) := by
      have hle : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
      have hlt' : (Nat.ceil (C / ε) : ℝ) < N := by
        simp [N]
      linarith
    have hKNsq : ((N : ℝ) ^ 2) ≤ K := by
      exact_mod_cast hK
    have hN_le_sqrtK : (N : ℝ) ≤ Real.sqrt K := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ N by positivity) (show (0 : ℝ) ≤ K by positivity)]
      exact hKNsq
    have hC_lt_epsN : C < ε * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_lt
    have hC_lt_eps_sqrtK : C < ε * Real.sqrt K := by
      exact lt_of_lt_of_le hC_lt_epsN (by gcongr)
    exact le_of_lt <| by
      calc
        C * Real.sqrt K
            < (ε * Real.sqrt K) * Real.sqrt K := by
                gcongr
        _ = ε * K := by
            rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]



theorem eventually_residueDiscrepancy_le_of_exceptionalError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueExceptionalErrorAt n q r) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, residueDiscrepancy n K q r ≤ ε * K := by
  rcases hErr with ⟨err, herr_bound, herr_small⟩
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := herr_small ε hε
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have hK_ge1 : K ≥ 1 := le_trans (by exact le_max_right K₀ 1) hK
  have hK_geK₀ : K ≥ K₀ := le_trans (by exact le_max_left K₀ 1) hK
  exact le_trans (herr_bound K hK_ge1).2 (hK₀ K hK_geK₀)



theorem not_macroscopicExceptionalSetAt_of_exceptionalError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueExceptionalErrorAt n q r) :
    ¬ MacroscopicExceptionalSetAt n q r := by
  intro hMacro
  rcases hMacro with ⟨c, hc_pos, hMacro⟩
  obtain ⟨K₀, hK₀⟩ := eventually_residueDiscrepancy_le_of_exceptionalError
    hErr (c / 2) (by linarith)
  obtain ⟨K, hK_ge, hMacroK⟩ := hMacro (max K₀ 1)
  have hK_geK₀ : K ≥ K₀ := le_trans (by exact le_max_left K₀ 1) hK_ge
  have hK_ge1 : K ≥ 1 := le_trans (by exact le_max_right K₀ 1) hK_ge
  have hupper : residueDiscrepancy n K q r ≤ (c / 2) * K := hK₀ K hK_geK₀
  have hK_pos : (0 : ℝ) < K := by
    have hK_pos_nat : 0 < K := by omega
    exact_mod_cast hK_pos_nat
  have hcontr : c * (K : ℝ) ≤ (c / 2) * K := le_trans hMacroK hupper
  nlinarith


theorem residueDensityAt_of_exceptionalError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueExceptionalErrorAt n q r) :
    ResidueDensityAt n q r := by
  intro ε hε
  have hhalf_pos : ε / 2 > 0 := by linarith
  obtain ⟨K₀, hK₀⟩ := eventually_residueDiscrepancy_le_of_exceptionalError hErr (ε / 2) hhalf_pos
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have hK_ge1 : K ≥ 1 := le_trans (by omega) hK
  have hK_geK₀ : K ≥ K₀ := le_trans (by exact le_max_left K₀ 1) hK
  have hdisc : residueDiscrepancy n K q r ≤ (ε / 2) * K := hK₀ K hK_geK₀
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK_ge1
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have h_eq :
      |(orbitResidueCount n K q r : ℝ) / K - 1 / (Nat.totient q : ℝ)| =
        residueDiscrepancy n K q r / K := by
    unfold residueDiscrepancy
    have hfield :
        (orbitResidueCount n K q r : ℝ) / K - 1 / (Nat.totient q : ℝ) =
          ((orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)) / K := by
      field_simp [hK_ne]
    rw [hfield, abs_div, abs_of_pos hK_pos]
  rw [h_eq]
  have hdiv : residueDiscrepancy n K q r / K ≤ ε / 2 :=
    (div_le_iff₀ hK_pos).2 hdisc
  exact lt_of_le_of_lt hdiv (by linarith)



theorem lowResidueEquidistributionInput_of_lowResidueSqrtErrorInput
    (hErr : LowResidueSqrtErrorInput) : LowResidueEquidistributionInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hErr n hn hn_odd
  exact ⟨residueDensityAt_of_sqrtError h4,
    residueDensityAt_of_sqrtError h8,
    residueDensityAt_of_sqrtError h16⟩



theorem lowResidueExceptionalErrorInput_of_lowResidueSqrtErrorInput
    (hErr : LowResidueSqrtErrorInput) : LowResidueExceptionalErrorInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hErr n hn hn_odd
  exact ⟨residueExceptionalErrorAt_of_sqrtError h4,
    residueExceptionalErrorAt_of_sqrtError h8,
    residueExceptionalErrorAt_of_sqrtError h16⟩



theorem lowResidueEquidistributionInput_of_lowResidueExceptionalErrorInput
    (hErr : LowResidueExceptionalErrorInput) : LowResidueEquidistributionInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hErr n hn hn_odd
  exact ⟨residueDensityAt_of_exceptionalError h4,
    residueDensityAt_of_exceptionalError h8,
    residueDensityAt_of_exceptionalError h16⟩



theorem lowValuationDensityInput_of_lowResidueExceptionalErrorInput
    (hErr : LowResidueExceptionalErrorInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_residueEquidistributionInput
    (lowResidueEquidistributionInput_of_lowResidueExceptionalErrorInput hErr)



theorem residueVonMangoldtErrorAt_of_sqrtError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueVonMangoldtSqrtErrorAt n q r) :
    ResidueVonMangoldtErrorAt n q r := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hErr
  refine ⟨fun K => C * Real.sqrt K, ?_, ?_⟩
  · intro K hK
    refine ⟨by positivity, ?_⟩
    simpa using hCbound K hK
  · intro ε hε
    let N : ℕ := Nat.ceil (C / ε) + 1
    refine ⟨N ^ 2, fun K hK => ?_⟩
    have hN_pos_nat : 0 < N := by
      simp [N]
    have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
    have hN_lt : C / ε < (N : ℝ) := by
      have hle : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
      have hlt' : (Nat.ceil (C / ε) : ℝ) < N := by
        simp [N]
      linarith
    have hKNsq : ((N : ℝ) ^ 2) ≤ K := by
      exact_mod_cast hK
    have hN_le_sqrtK : (N : ℝ) ≤ Real.sqrt K := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ N by positivity) (show (0 : ℝ) ≤ K by positivity)]
      exact hKNsq
    have hC_lt_epsN : C < ε * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_lt
    have hC_lt_eps_sqrtK : C < ε * Real.sqrt K := by
      exact lt_of_lt_of_le hC_lt_epsN (by gcongr)
    have hSqrt_pos : 0 < Real.sqrt K := by
      rw [Real.sqrt_pos]
      exact_mod_cast hK_pos_nat
    exact le_of_lt <| by
      calc
        C * Real.sqrt K
            < (ε * Real.sqrt K) * Real.sqrt K := by
                nlinarith
        _ = ε * K := by
            rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]



theorem orbitVonMangoldtTotalErrorAt_of_sqrtError
    {n : ℕ} (hErr : OrbitVonMangoldtTotalSqrtErrorAt n) :
    OrbitVonMangoldtTotalErrorAt n := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hErr
  refine ⟨fun K => C * Real.sqrt K, ?_, ?_⟩
  · intro K hK
    refine ⟨by positivity, ?_⟩
    simpa using hCbound K hK
  · intro ε hε
    let N : ℕ := Nat.ceil (C / ε) + 1
    refine ⟨N ^ 2, fun K hK => ?_⟩
    have hN_pos_nat : 0 < N := by
      simp [N]
    have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
    have hN_lt : C / ε < (N : ℝ) := by
      have hle : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
      have hlt' : (Nat.ceil (C / ε) : ℝ) < N := by
        simp [N]
      linarith
    have hKNsq : ((N : ℝ) ^ 2) ≤ K := by
      exact_mod_cast hK
    have hN_le_sqrtK : (N : ℝ) ≤ Real.sqrt K := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ N by positivity) (show (0 : ℝ) ≤ K by positivity)]
      exact hKNsq
    have hC_lt_epsN : C < ε * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_lt
    have hC_lt_eps_sqrtK : C < ε * Real.sqrt K := by
      exact lt_of_lt_of_le hC_lt_epsN (by gcongr)
    have hSqrt_pos : 0 < Real.sqrt K := by
      rw [Real.sqrt_pos]
      exact_mod_cast hK_pos_nat
    exact le_of_lt <| by
      calc
        C * Real.sqrt K
            < (ε * Real.sqrt K) * Real.sqrt K := by
                nlinarith
        _ = ε * K := by
            rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]



theorem residueVonMangoldtDeweightingAt_of_sqrtError
    {n q : ℕ} [NeZero q] {r : ZMod q}
    (hErr : ResidueVonMangoldtDeweightingSqrtErrorAt n q r) :
    ResidueVonMangoldtDeweightingAt n q r := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hErr
  refine ⟨fun K => C * Real.sqrt K, ?_, ?_⟩
  · intro K hK
    refine ⟨by positivity, ?_⟩
    simpa using hCbound K hK
  · intro ε hε
    let N : ℕ := Nat.ceil (C / ε) + 1
    refine ⟨N ^ 2, fun K hK => ?_⟩
    have hN_pos_nat : 0 < N := by
      simp [N]
    have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
    have hN_lt : C / ε < (N : ℝ) := by
      have hle : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
      have hlt' : (Nat.ceil (C / ε) : ℝ) < N := by
        simp [N]
      linarith
    have hKNsq : ((N : ℝ) ^ 2) ≤ K := by
      exact_mod_cast hK
    have hN_le_sqrtK : (N : ℝ) ≤ Real.sqrt K := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ N by positivity) (show (0 : ℝ) ≤ K by positivity)]
      exact hKNsq
    have hC_lt_epsN : C < ε * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_lt
    have hC_lt_eps_sqrtK : C < ε * Real.sqrt K := by
      exact lt_of_lt_of_le hC_lt_epsN (by gcongr)
    have hSqrt_pos : 0 < Real.sqrt K := by
      rw [Real.sqrt_pos]
      exact_mod_cast hK_pos_nat
    exact le_of_lt <| by
      calc
        C * Real.sqrt K
            < (ε * Real.sqrt K) * Real.sqrt K := by
                nlinarith
        _ = ε * K := by
            rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]



theorem orbitVonMangoldtTotalSqrtErrorAt_of_centeredCharSqrtBoundAt
    (n q : ℕ) [NeZero q]
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hCentered : OrbitCenteredVonMangoldtCharSqrtBoundAt n q) :
    OrbitVonMangoldtTotalSqrtErrorAt n := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hCentered 1
  refine ⟨C, hC_nonneg, fun K hK => ?_⟩
  have hone : ∀ i ∈ range K,
      (1 : DirichletCharacter ℂ q) (((collatzOrbit n i : ℕ) : ZMod q)) = (1 : ℂ) :=
    fun i _ => MulChar.one_apply ((ZMod.isUnit_iff_coprime _ q).mpr (hcop i))
  have hsum :
      ∑ i ∈ range K,
          (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (((collatzOrbit n i : ℕ) : ZMod q))) =
        (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) := by
    calc
      ∑ i ∈ range K,
          (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (((collatzOrbit n i : ℕ) : ZMod q)))
          = ∑ i ∈ range K, (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hone i hi, mul_one]
      _ = (((∑ i ∈ range K, (Λ (collatzOrbit n i) - 1 : ℝ)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum]
      _ = (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) := by
            congr 1
            calc
              ∑ i ∈ range K, (Λ (collatzOrbit n i) - 1 : ℝ)
                  = (∑ i ∈ range K, Λ (collatzOrbit n i)) - ∑ i ∈ range K, (1 : ℝ) := by
                      rw [Finset.sum_sub_distrib]
              _ = orbitVonMangoldtTotal n K - K := by
                    simp [orbitVonMangoldtTotal]
  have h := hCbound K hK
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h



theorem orbitVonMangoldtCharSqrtBoundAt_of_centeredAndUnweighted
    {n q : ℕ}
    (hCentered : OrbitCenteredVonMangoldtCharSqrtBoundAt n q)
    (hRaw : OrbitCharSqrtBoundAt n q) :
    OrbitVonMangoldtCharSqrtBoundAt n q := by
  intro χ hχ
  obtain ⟨Ccenter, hCcenter_nonneg, hCenterBound⟩ := hCentered χ
  obtain ⟨Craw, hCraw_nonneg, hRawBound⟩ := hRaw χ hχ
  refine ⟨Ccenter + Craw, add_nonneg hCcenter_nonneg hCraw_nonneg, fun K hK => ?_⟩
  have hsplit :
      ∑ i ∈ range K,
          (((Λ (collatzOrbit n i) : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q))) =
        (∑ i ∈ range K,
          ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q))))) +
        ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q)) := by
    calc
      ∑ i ∈ range K,
          (((Λ (collatzOrbit n i) : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q)))
          = ∑ i ∈ range K,
              ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
                χ (((collatzOrbit n i : ℕ) : ZMod q))) +
                χ (((collatzOrbit n i : ℕ) : ZMod q))) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hdecomp :
                      (((Λ (collatzOrbit n i) : ℝ) : ℂ)) =
                        (1 : ℂ) + (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ)) := by
                    norm_num
                  calc
                    (((Λ (collatzOrbit n i) : ℝ) : ℂ) *
                        χ (((collatzOrbit n i : ℕ) : ZMod q)))
                        = χ (((collatzOrbit n i : ℕ) : ZMod q)) *
                            (((Λ (collatzOrbit n i) : ℝ) : ℂ)) := by
                              ring
                    _ = χ (((collatzOrbit n i : ℕ) : ZMod q)) *
                          (1 + (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ))) := by
                            rw [hdecomp]
                    _ =
                        ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
                          χ (((collatzOrbit n i : ℕ) : ZMod q))) +
                          χ (((collatzOrbit n i : ℕ) : ZMod q))) := by
                            ring
      _ = (∑ i ∈ range K,
          ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q))))) +
          ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q)) := by
              rw [Finset.sum_add_distrib]
  rw [hsplit]
  calc
    ‖∑ i ∈ range K,
        ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
          χ (((collatzOrbit n i : ℕ) : ZMod q)))) +
        ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖
        ≤ ‖∑ i ∈ range K,
            ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
              χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ +
          ‖∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ := by
            exact norm_add_le _ _
    _ ≤ Ccenter * Real.sqrt K + Craw * Real.sqrt K := by
          gcongr
          · exact hCenterBound K hK
          · exact hRawBound K hK
    _ = (Ccenter + Craw) * Real.sqrt K := by
          ring



theorem residueVonMangoldtDeweightingSqrtErrorAt_of_sqrtData
    {n q : ℕ} [NeZero q] {r : ZMod q} (hq : q ≥ 2)
    (hWeighted : ResidueVonMangoldtSqrtErrorAt n q r)
    (hRaw : ResidueSqrtErrorAt n q r)
    (hTotal : OrbitVonMangoldtTotalSqrtErrorAt n) :
    ResidueVonMangoldtDeweightingSqrtErrorAt n q r := by
  obtain ⟨Cw, hCw_nonneg, hCw_bound⟩ := hWeighted
  obtain ⟨Cr, hCr_nonneg, hCr_bound⟩ := hRaw
  obtain ⟨Ct, hCt_nonneg, hCt_bound⟩ := hTotal
  have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast hphi_pos_nat
  have hphi_ge_one_nat : 1 ≤ Nat.totient q := Nat.succ_le_of_lt hphi_pos_nat
  have hphi_ge_one : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast hphi_ge_one_nat
  have hphi_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hphi_pos
  refine ⟨Cw + Cr + Ct, by linarith, ?_⟩
  intro K hK
  have hW := hCw_bound K hK
  have hR := hCr_bound K hK
  have hT := hCt_bound K hK
  have hT_scaled :
      |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) -
          (K : ℝ) / (Nat.totient q : ℝ)| ≤ Ct * Real.sqrt K := by
    have h_eq :
        |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| =
          |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) := by
      have hfield :
          orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ) =
            (orbitVonMangoldtTotal n K - K) / (Nat.totient q : ℝ) := by
        field_simp [hphi_ne]
      rw [hfield, abs_div, abs_of_pos hphi_pos]
    rw [h_eq]
    have hdiv_le : |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) ≤
        |orbitVonMangoldtTotal n K - K| := by
      have habs_nonneg : 0 ≤ |orbitVonMangoldtTotal n K - K| := abs_nonneg _
      rw [div_le_iff₀ hphi_pos]
      nlinarith
    exact le_trans hdiv_le hT
  have htri1 :
      |orbitVonMangoldtResidueSum n K q r - (orbitResidueCount n K q r : ℝ)| ≤
        |orbitVonMangoldtResidueSum n K q r - (K : ℝ) / (Nat.totient q : ℝ)| +
          |(orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| := by
    simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc] using
      (abs_sub_le (orbitVonMangoldtResidueSum n K q r)
        ((K : ℝ) / (Nat.totient q : ℝ)) (orbitResidueCount n K q r : ℝ))
  have htri2 :
      |orbitVonMangoldtResidueSum n K q r - (K : ℝ) / (Nat.totient q : ℝ)| ≤
        |orbitVonMangoldtResidueSum n K q r -
            orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| +
          |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) -
            (K : ℝ) / (Nat.totient q : ℝ)| := by
    simpa using
      (abs_sub_le (orbitVonMangoldtResidueSum n K q r)
        (orbitVonMangoldtTotal n K / (Nat.totient q : ℝ))
        ((K : ℝ) / (Nat.totient q : ℝ)))
  have hmain :
      |orbitVonMangoldtResidueSum n K q r - (orbitResidueCount n K q r : ℝ)| ≤
        (Cw + Cr + Ct) * Real.sqrt K := by
    linarith
  simpa [add_mul, add_assoc, add_left_comm, add_comm] using hmain

private theorem vm_units_inv_mul_eq_one_iff {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) (x : ZMod q) :
    (↑(u⁻¹) : ZMod q) * x = 1 ↔ x = (↑u : ZMod q) := by
  constructor
  · intro h
    have h1 : (↑u : ZMod q) * ((↑(u⁻¹) : ZMod q) * x) = (↑u : ZMod q) := by
      rw [h, mul_one]
    simp only [← mul_assoc] at h1
    have h2 : (↑u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := by
      exact_mod_cast u.mul_inv
    rw [h2, one_mul] at h1
    exact h1
  · intro h
    rw [h]
    exact_mod_cast u.inv_mul

private theorem vm_char_orthog {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) (x : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q) * x) =
      if x = (↑u : ZMod q) then (Nat.totient q : ℂ) else 0 := by
  rw [DirichletCharacter.sum_characters_eq]
  simp only [vm_units_inv_mul_eq_one_iff]

private theorem vm_char_norm_unit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) : ‖χ (↑u : ZMod q)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one])
    (Fintype.card_pos.ne')

private theorem vm_weighted_residue_char_identity {q : ℕ} [NeZero q]
    (f : ℕ → ZMod q) (w : ℕ → ℂ) (K : ℕ) (u : (ZMod q)ˣ) :
    (Nat.totient q : ℂ) * (∑ i ∈ range K, if f i = ↑u then w i else 0) =
      ∑ χ : DirichletCharacter ℂ q,
        χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, w i * χ (f i) := by
  calc
    (Nat.totient q : ℂ) * (∑ i ∈ range K, if f i = ↑u then w i else 0)
        = ∑ i ∈ range K, (Nat.totient q : ℂ) * (if f i = ↑u then w i else 0) := by
            rw [Finset.mul_sum]
    _ = ∑ i ∈ range K, (if f i = ↑u then (Nat.totient q : ℂ) else 0) * w i := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : f i = ↑u <;> simp [h]
    _ = ∑ i ∈ range K,
          (∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q) * f i)) * w i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [vm_char_orthog]
    _ = ∑ i ∈ range K,
          (∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * χ (f i)) * w i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [show (∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q) * f i)) =
              ∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * χ (f i) by
                apply Finset.sum_congr rfl
                intro χ hχ
                rw [← map_mul]]
    _ = ∑ i ∈ range K,
          ∑ χ : DirichletCharacter ℂ q, (χ (↑(u⁻¹) : ZMod q) * χ (f i)) * w i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
    _ = ∑ i ∈ range K,
          ∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * (w i * χ (f i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [show (∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * χ (f i) * w i) =
              ∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * (w i * χ (f i)) by
                apply Finset.sum_congr rfl
                intro χ hχ
                ring]
    _ = ∑ χ : DirichletCharacter ℂ q,
          ∑ i ∈ range K, χ (↑(u⁻¹) : ZMod q) * (w i * χ (f i)) := by
          rw [Finset.sum_comm]
    _ = ∑ χ : DirichletCharacter ℂ q,
          χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, w i * χ (f i) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [Finset.mul_sum]

open Classical in
theorem residueSqrtErrorAt_of_fourierSqrtBoundAt
    (n q : ℕ) [NeZero q] (hq : q ≥ 2)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (u : (ZMod q)ˣ)
    (hFourier : OrbitResidueFourierSqrtBoundAt n q u) :
    ResidueSqrtErrorAt n q (u : ZMod q) := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := hFourier
  have hφ_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  let f : ℕ → ZMod q := fun i => ((collatzOrbit n i : ℕ) : ZMod q)
  have hf_unit : ∀ i, IsUnit (f i) :=
    fun i => (ZMod.isUnit_iff_coprime _ q).mpr (hcop i)
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  refine ⟨C / (Nat.totient q : ℝ), div_nonneg hC_nonneg hφ_pos.le, ?_⟩
  intro K hK
  let g : DirichletCharacter ℂ q → ℂ :=
    fun χ => χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i)
  have h_count_eq :
      (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) =
        ∑ i ∈ range K, if f i = ↑u then (1 : ℂ) else 0 := by
    simp [orbitResidueCount, f]
  have h_id :
      (Nat.totient q : ℂ) * (∑ i ∈ range K, if f i = ↑u then (1 : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i) := by
    simpa [f] using vm_weighted_residue_char_identity f (fun _ => (1 : ℂ)) K u
  have h_principal_sum :
      ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (K : ℂ) := by
    have hone : ∀ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (1 : ℂ) :=
      fun i _ => MulChar.one_apply (hf_unit i)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h_principal_u : (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) = 1 :=
    MulChar.one_apply (Units.isUnit u⁻¹)
  have h_principal_term : g 1 = (K : ℂ) := by
    change (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) *
      ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (K : ℂ)
    rw [h_principal_u, one_mul, h_principal_sum]
  have h_split :
      ∑ χ : DirichletCharacter ℂ q, g χ = g 1 + ∑ χ ∈ S, g χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h_diff :
      (↑(Nat.totient q) : ℂ) * (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) -
        (K : ℂ) =
      orbitResidueFourierRemainder n K q u := by
    rw [h_count_eq, h_id]
    have hsumg :
        ∑ χ : DirichletCharacter ℂ q, χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i) =
          ∑ χ : DirichletCharacter ℂ q, g χ := by
      simp [g]
    rw [hsumg, h_split, h_principal_term]
    ring_nf
    simp [orbitResidueFourierRemainder, g, S, f]
  have h_norm_eq :
      ‖(↑(Nat.totient q) : ℂ) * (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) -
          (K : ℂ)‖ =
        |(↑(Nat.totient q) : ℝ) * (orbitResidueCount n K q (u : ZMod q) : ℝ) - K| := by
    have :
        (↑(Nat.totient q) : ℂ) * (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) -
            (K : ℂ) =
          (((↑(Nat.totient q) : ℝ) * (orbitResidueCount n K q (u : ZMod q) : ℝ) - K : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h_real_bound :
      |(↑(Nat.totient q) : ℝ) * (orbitResidueCount n K q (u : ZMod q) : ℝ) - K| ≤
        C * Real.sqrt K := by
    rw [← h_norm_eq, h_diff]
    exact hCbound K hK
  have h_scaled :
      (↑(Nat.totient q) : ℝ) *
          |(orbitResidueCount n K q (u : ZMod q) : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt K := by
    have h_factor :
        (↑(Nat.totient q) : ℝ) *
            ((orbitResidueCount n K q (u : ZMod q) : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)) =
          (↑(Nat.totient q) : ℝ) * (orbitResidueCount n K q (u : ZMod q) : ℝ) - K := by
      field_simp [hφ_ne]
    have :
        |(↑(Nat.totient q) : ℝ) *
            ((orbitResidueCount n K q (u : ZMod q) : ℝ) - (K : ℝ) / (Nat.totient q : ℝ))| ≤
          C * Real.sqrt K := by
      simpa [h_factor] using h_real_bound
    simpa [abs_mul, abs_of_pos hφ_pos] using this
  have h_final :
      |(orbitResidueCount n K q (u : ZMod q) : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| ≤
        (C * Real.sqrt K) / (Nat.totient q : ℝ) := by
    exact (le_div_iff₀ hφ_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h_scaled)
  have h_rhs :
      (C * Real.sqrt K) / (Nat.totient q : ℝ) =
        (C / (Nat.totient q : ℝ)) * Real.sqrt K := by
    field_simp [hφ_ne]
  simpa [residueDiscrepancy, h_rhs] using h_final

open Classical in
theorem orbitResidueFourierSqrtBoundAt_of_charSqrtBoundAt
    {n q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (hSqrt : OrbitCharSqrtBoundAt n q) :
    OrbitResidueFourierSqrtBoundAt n q u := by
  have h_char_bounds : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K ≥ 1, χ ≠ 1 →
        ‖∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ ≤ C * Real.sqrt K := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, by positivity, fun _ _ hne => absurd hχ hne⟩
    · obtain ⟨C, hC_nonneg, hCbound⟩ := hSqrt χ hχ
      exact ⟨C, hC_nonneg, fun K hK _ => hCbound K hK⟩
  choose C_of hC_nonneg_of hCbound_of using h_char_bounds
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let B : ℝ := ∑ χ ∈ S, C_of χ
  have hB_nonneg : 0 ≤ B := by
    have hsum : 0 ≤ ∑ χ ∈ S, C_of χ := Finset.sum_nonneg fun χ _ => hC_nonneg_of χ
    simpa [B] using hsum
  refine ⟨B, hB_nonneg, ?_⟩
  intro K hK
  have h_each_le : ∀ χ ∈ S,
      ‖∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ ≤ C_of χ * Real.sqrt K := by
    intro χ hχ
    exact hCbound_of χ K hK (Finset.ne_of_mem_erase hχ)
  calc
    ‖orbitResidueFourierRemainder n K q u‖
        = ‖∑ χ ∈ S, χ (↑(u⁻¹) : ZMod q) *
            ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ := by
              simp [orbitResidueFourierRemainder, S]
    _ ≤ ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q) *
            ∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ := by
              exact norm_sum_le _ _
    _ = ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q)‖ *
          ‖∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ := by
            congr 1
            ext χ
            exact norm_mul _ _
    _ = ∑ χ ∈ S, ‖∑ i ∈ range K, χ (((collatzOrbit n i : ℕ) : ZMod q))‖ := by
          congr 1
          ext χ
          rw [vm_char_norm_unit χ u⁻¹, one_mul]
    _ ≤ ∑ χ ∈ S, C_of χ * Real.sqrt K := by
          exact Finset.sum_le_sum fun χ hχ => h_each_le χ hχ
    _ = B * Real.sqrt K := by
          simp [B, Finset.sum_mul]

open Classical in
theorem orbitCenteredResidueFourierSqrtBoundAt_of_centeredCharSqrtBoundAt
    {n q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (hCentered : OrbitCenteredVonMangoldtCharSqrtBoundAt n q) :
    OrbitCenteredResidueFourierSqrtBoundAt n q u := by
  have h_char_bounds : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K ≥ 1,
        ‖∑ i ∈ range K,
            ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
              χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ ≤ C * Real.sqrt K := by
    intro χ
    exact hCentered χ
  choose C_of hC_nonneg_of hCbound_of using h_char_bounds
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let B : ℝ := ∑ χ ∈ S, C_of χ
  have hB_nonneg : 0 ≤ B := by
    have hsum : 0 ≤ ∑ χ ∈ S, C_of χ := Finset.sum_nonneg fun χ _ => hC_nonneg_of χ
    simpa [B] using hsum
  refine ⟨B, hB_nonneg, ?_⟩
  intro K hK
  have h_each_le : ∀ χ ∈ S,
      ‖∑ i ∈ range K,
          ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
            χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ ≤ C_of χ * Real.sqrt K := by
    intro χ hχ
    exact hCbound_of χ K hK
  calc
    ‖orbitCenteredResidueFourierRemainder n K q u‖
        = ‖∑ χ ∈ S, χ (↑(u⁻¹) : ZMod q) *
            ∑ i ∈ range K,
              ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
                χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ := by
              simp [orbitCenteredResidueFourierRemainder, S]
    _ ≤ ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q) *
            ∑ i ∈ range K,
              ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
                χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ := by
              exact norm_sum_le _ _
    _ = ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q)‖ *
          ‖∑ i ∈ range K,
              ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
                χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ := by
            congr 1
            ext χ
            exact norm_mul _ _
    _ = ∑ χ ∈ S, ‖∑ i ∈ range K,
            ((((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ) *
              χ (((collatzOrbit n i : ℕ) : ZMod q))))‖ := by
          congr 1
          ext χ
          rw [vm_char_norm_unit χ u⁻¹, one_mul]
    _ ≤ ∑ χ ∈ S, C_of χ * Real.sqrt K := by
          exact Finset.sum_le_sum fun χ hχ => h_each_le χ hχ
    _ = B * Real.sqrt K := by
          simp [B, Finset.sum_mul]

open Classical in
theorem residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
    (n q : ℕ) [NeZero q] (hq : q ≥ 2)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (u : (ZMod q)ˣ)
    (hTotal : OrbitVonMangoldtTotalSqrtErrorAt n)
    (hFourier : OrbitCenteredResidueFourierSqrtBoundAt n q u) :
    ResidueVonMangoldtDeweightingSqrtErrorAt n q (u : ZMod q) := by
  obtain ⟨Ct, hCt_nonneg, hTbound⟩ := hTotal
  obtain ⟨Cf, hCf_nonneg, hFbound⟩ := hFourier
  have hφ_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  let f : ℕ → ZMod q := fun i => ((collatzOrbit n i : ℕ) : ZMod q)
  let w : ℕ → ℂ := fun i => (((Λ (collatzOrbit n i) - 1 : ℝ) : ℂ))
  have hf_unit : ∀ i, IsUnit (f i) :=
    fun i => (ZMod.isUnit_iff_coprime _ q).mpr (hcop i)
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  refine ⟨(Ct + Cf) / (Nat.totient q : ℝ), div_nonneg (by linarith) hφ_pos.le, ?_⟩
  intro K hK
  let g : DirichletCharacter ℂ q → ℂ :=
    fun χ => χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, w i * χ (f i)
  have h_weight_eq :
      (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) =
        ∑ i ∈ range K,
          if f i = ↑u then (((Λ (collatzOrbit n i) : ℝ) : ℂ)) else 0 := by
    unfold orbitVonMangoldtResidueSum f
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : (((collatzOrbit n i : ℕ) : ZMod q)) = ↑u
    · simp [h]
    · simp [h]
  have h_count_eq :
      (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) =
        ∑ i ∈ range K, if f i = ↑u then (1 : ℂ) else 0 := by
    simp [orbitResidueCount, f]
  have h_deweight_eq :
      (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
          (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)) =
        ∑ i ∈ range K, if f i = ↑u then w i else 0 := by
    rw [h_weight_eq, h_count_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : f i = ↑u
    · simp [w, h]
    · simp [w, h]
  have h_id :=
    vm_weighted_residue_char_identity f w K u
  have h_principal_sum :
      ∑ i ∈ range K, w i * (1 : DirichletCharacter ℂ q) (f i) =
        (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) := by
    have hone : ∀ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (1 : ℂ) :=
      fun i _ => MulChar.one_apply (hf_unit i)
    calc
      ∑ i ∈ range K, w i * (1 : DirichletCharacter ℂ q) (f i)
          = ∑ i ∈ range K, w i := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hone i hi, mul_one]
      _ = (((∑ i ∈ range K, (Λ (collatzOrbit n i) - 1 : ℝ)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum]
      _ = (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) := by
            congr 1
            calc
              ∑ i ∈ range K, (Λ (collatzOrbit n i) - 1 : ℝ)
                  = (∑ i ∈ range K, Λ (collatzOrbit n i)) - ∑ i ∈ range K, (1 : ℝ) := by
                      rw [Finset.sum_sub_distrib]
              _ = orbitVonMangoldtTotal n K - K := by
                    simp [orbitVonMangoldtTotal]
  have h_principal_u : (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) = 1 :=
    MulChar.one_apply (Units.isUnit u⁻¹)
  have h_principal_term : g 1 = (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) := by
    change (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) *
      ∑ i ∈ range K, w i * (1 : DirichletCharacter ℂ q) (f i) =
        (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ))
    rw [h_principal_u, one_mul, h_principal_sum]
  have h_split :
      ∑ χ : DirichletCharacter ℂ q, g χ = g 1 + ∑ χ ∈ S, g χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h_diff :
      (↑(Nat.totient q) : ℂ) *
          ((((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
            (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ))) =
        (((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) +
          orbitCenteredResidueFourierRemainder n K q u := by
    rw [h_deweight_eq, h_id, h_split, h_principal_term]
    simp [orbitCenteredResidueFourierRemainder, g, S, f, w]
  have h_norm_le :
      ‖(↑(Nat.totient q) : ℂ) *
          ((((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
            (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)))‖ ≤
        Ct * Real.sqrt K + Cf * Real.sqrt K := by
    rw [h_diff]
    calc
      ‖(((orbitVonMangoldtTotal n K - K : ℝ) : ℂ)) +
          orbitCenteredResidueFourierRemainder n K q u‖
          ≤ ‖(((orbitVonMangoldtTotal n K - K : ℝ) : ℂ))‖ +
            ‖orbitCenteredResidueFourierRemainder n K q u‖ := by
                exact norm_add_le _ _
      _ ≤ Ct * Real.sqrt K + Cf * Real.sqrt K := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            gcongr
            · exact hTbound K hK
            · exact hFbound K hK
  have h_norm_eq :
      ‖(↑(Nat.totient q) : ℂ) *
          ((((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
            (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ)))‖ =
        |(↑(Nat.totient q) : ℝ) *
            (orbitVonMangoldtResidueSum n K q (u : ZMod q) -
              (orbitResidueCount n K q (u : ZMod q) : ℝ))| := by
    have :
        (↑(Nat.totient q) : ℂ) *
            ((((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
              (((orbitResidueCount n K q (u : ZMod q) : ℕ) : ℂ))) =
          (((↑(Nat.totient q) : ℝ) *
              (orbitVonMangoldtResidueSum n K q (u : ZMod q) -
                (orbitResidueCount n K q (u : ZMod q) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h_scaled :
      (↑(Nat.totient q) : ℝ) *
          |orbitVonMangoldtResidueSum n K q (u : ZMod q) -
            (orbitResidueCount n K q (u : ZMod q) : ℝ)| ≤
        Ct * Real.sqrt K + Cf * Real.sqrt K := by
    have h_abs_scaled :
        |(↑(Nat.totient q) : ℝ) *
            (orbitVonMangoldtResidueSum n K q (u : ZMod q) -
              (orbitResidueCount n K q (u : ZMod q) : ℝ))| ≤
          Ct * Real.sqrt K + Cf * Real.sqrt K := by
      rw [← h_norm_eq]
      exact h_norm_le
    simpa [abs_mul, abs_of_pos hφ_pos] using h_abs_scaled
  have h_final :
      |orbitVonMangoldtResidueSum n K q (u : ZMod q) -
        (orbitResidueCount n K q (u : ZMod q) : ℝ)| ≤
        ((Ct + Cf) * Real.sqrt K) / (Nat.totient q : ℝ) := by
    have hsum :
        Ct * Real.sqrt K + Cf * Real.sqrt K = (Ct + Cf) * Real.sqrt K := by ring
    rw [hsum] at h_scaled
    exact (le_div_iff₀ hφ_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h_scaled)
  have h_rhs :
      ((Ct + Cf) * Real.sqrt K) / (Nat.totient q : ℝ) =
        ((Ct + Cf) / (Nat.totient q : ℝ)) * Real.sqrt K := by
    field_simp [hφ_ne]
  simpa [h_rhs] using h_final



theorem residueVonMangoldtSqrtErrorAt_of_deweighting_and_raw_and_totalSqrt
    {n q : ℕ} [NeZero q] {r : ZMod q} (hq : q ≥ 2)
    (hDeweight : ResidueVonMangoldtDeweightingSqrtErrorAt n q r)
    (hRaw : ResidueSqrtErrorAt n q r)
    (hTotal : OrbitVonMangoldtTotalSqrtErrorAt n) :
    ResidueVonMangoldtSqrtErrorAt n q r := by
  obtain ⟨Cd, hCd_nonneg, hDbound⟩ := hDeweight
  obtain ⟨Cr, hCr_nonneg, hRbound⟩ := hRaw
  obtain ⟨Ct, hCt_nonneg, hTbound⟩ := hTotal
  have hφ_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hφ_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast hφ_pos_nat
  have hφ_ge_one_nat : 1 ≤ Nat.totient q := Nat.succ_le_of_lt hφ_pos_nat
  have hφ_ge_one : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast hφ_ge_one_nat
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  refine ⟨Cd + Cr + Ct, by linarith, ?_⟩
  intro K hK
  have hD := hDbound K hK
  have hR := hRbound K hK
  have hT := hTbound K hK
  have hT_scaled :
      |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) -
          (K : ℝ) / (Nat.totient q : ℝ)| ≤ Ct * Real.sqrt K := by
    have h_eq :
        |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| =
          |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) := by
      have hfield :
          orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ) =
            (orbitVonMangoldtTotal n K - K) / (Nat.totient q : ℝ) := by
        field_simp [hφ_ne]
      rw [hfield, abs_div, abs_of_pos hφ_pos]
    rw [h_eq]
    have hdiv_le : |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) ≤
        |orbitVonMangoldtTotal n K - K| := by
      have habs_nonneg : 0 ≤ |orbitVonMangoldtTotal n K - K| := abs_nonneg _
      rw [div_le_iff₀ hφ_pos]
      nlinarith
    exact le_trans hdiv_le hT
  have htri1 :
      |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        |orbitVonMangoldtResidueSum n K q r - (orbitResidueCount n K q r : ℝ)| +
          |(orbitResidueCount n K q r : ℝ) -
            orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| := by
    simpa using
      (abs_sub_le (orbitVonMangoldtResidueSum n K q r)
        (orbitResidueCount n K q r : ℝ)
        (orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)))
  have htri2 :
      |(orbitResidueCount n K q r : ℝ) - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        |(orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| +
          |(K : ℝ) / (Nat.totient q : ℝ) -
            orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| := by
    simpa [abs_sub_comm] using
      (abs_sub_le (orbitResidueCount n K q r : ℝ)
        ((K : ℝ) / (Nat.totient q : ℝ))
        (orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)))
  have hmain :
      |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        (Cd + Cr + Ct) * Real.sqrt K := by
    have hT_scaled' :
        |(K : ℝ) / (Nat.totient q : ℝ) - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
          Ct * Real.sqrt K := by
      simpa [abs_sub_comm] using hT_scaled
    have hmid :
        |(orbitResidueCount n K q r : ℝ) - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
          Cr * Real.sqrt K + Ct * Real.sqrt K := by
      exact le_trans htri2 (by linarith [hR, hT_scaled'])
    have hmain' :
        |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
          Cd * Real.sqrt K + (Cr * Real.sqrt K + Ct * Real.sqrt K) := by
      exact le_trans htri1 (by linarith [hD, hmid])
    linarith
  simpa [add_mul, add_assoc, add_left_comm, add_comm] using hmain

open Classical in
theorem residueVonMangoldtSqrtErrorAt_of_charSqrtBoundAt
    (n q : ℕ) [NeZero q] (hq : q ≥ 2)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hSqrtAt : OrbitVonMangoldtCharSqrtBoundAt n q)
    (u : (ZMod q)ˣ) :
    ResidueVonMangoldtSqrtErrorAt n q (u : ZMod q) := by
  have hφ_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  let f : ℕ → ZMod q := fun i => ((collatzOrbit n i : ℕ) : ZMod q)
  let w : ℕ → ℂ := fun i => (((Λ (collatzOrbit n i) : ℝ) : ℂ))
  have hf_unit : ∀ i, IsUnit (f i) :=
    fun i => (ZMod.isUnit_iff_coprime _ q).mpr (hcop i)
  have h_char_bounds : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K ≥ 1, χ ≠ 1 → ‖∑ i ∈ range K, w i * χ (f i)‖ ≤ C * Real.sqrt K := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, by positivity, fun _ _ hne => absurd hχ hne⟩
    · obtain ⟨C, hC_nonneg, hCbound⟩ := hSqrtAt χ hχ
      exact ⟨C, hC_nonneg, fun K hK _ => hCbound K hK⟩
  choose C_of hC_nonneg_of hCbound_of using h_char_bounds
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  let B : ℝ := ∑ χ ∈ S, C_of χ
  have hB_nonneg : 0 ≤ B := by
    have hsum : 0 ≤ ∑ χ ∈ S, C_of χ := Finset.sum_nonneg fun χ _ => hC_nonneg_of χ
    simpa [B] using hsum
  refine ⟨B / (Nat.totient q : ℝ), div_nonneg hB_nonneg hφ_pos.le, ?_⟩
  intro K hK
  have h_weight_count_eq :
      (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) =
        ∑ i ∈ range K, if f i = ↑u then w i else 0 := by
    unfold orbitVonMangoldtResidueSum f w
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : (((collatzOrbit n i : ℕ) : ZMod q)) = ↑u
    · simp [h]
    · simp [h]
  have h_total_eq :
      (((orbitVonMangoldtTotal n K : ℝ) : ℂ)) = ∑ i ∈ range K, w i := by
    simp [orbitVonMangoldtTotal, w]
  let g : DirichletCharacter ℂ q → ℂ :=
    fun χ => χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, w i * χ (f i)
  have h_id := vm_weighted_residue_char_identity f w K u
  have h_principal_sum :
      ∑ i ∈ range K, w i * (1 : DirichletCharacter ℂ q) (f i) =
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ) := by
    have hone : ∀ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (1 : ℂ) :=
      fun i _ => MulChar.one_apply (hf_unit i)
    rw [Finset.sum_congr rfl (fun i hi => by rw [hone i hi, mul_one]), h_total_eq]
  have h_principal_u : (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) = 1 :=
    MulChar.one_apply (Units.isUnit u⁻¹)
  have h_principal_term : g 1 = ((orbitVonMangoldtTotal n K : ℝ) : ℂ) := by
    change (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) *
      ∑ i ∈ range K, w i * (1 : DirichletCharacter ℂ q) (f i) =
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ)
    rw [h_principal_u, one_mul, h_principal_sum]
  have h_split : ∑ χ : DirichletCharacter ℂ q, g χ =
      g 1 + ∑ χ ∈ S, g χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h_diff :
      (↑(Nat.totient q) : ℂ) *
          (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ) =
      ∑ χ ∈ S, g χ := by
    rw [h_weight_count_eq, h_id, h_split, h_principal_term, add_sub_cancel_left]
  have h_norm_le :
      ‖(↑(Nat.totient q) : ℂ) *
          (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ)‖ ≤
      ∑ χ ∈ S, ‖∑ i ∈ range K, w i * χ (f i)‖ := by
    rw [h_diff]
    calc ‖∑ χ ∈ S, g χ‖
        ≤ ∑ χ ∈ S, ‖g χ‖ := norm_sum_le _ _
      _ = ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q)‖ * ‖∑ i ∈ range K, w i * χ (f i)‖ := by
          congr 1
          ext χ
          exact norm_mul _ _
      _ = ∑ χ ∈ S, ‖∑ i ∈ range K, w i * χ (f i)‖ := by
          congr 1
          ext χ
          rw [vm_char_norm_unit χ u⁻¹, one_mul]
  have h_each_le : ∀ χ ∈ S, ‖∑ i ∈ range K, w i * χ (f i)‖ ≤ C_of χ * Real.sqrt K := by
    intro χ hχ
    exact hCbound_of χ K hK (Finset.ne_of_mem_erase hχ)
  have h_sum_le : ∑ χ ∈ S, ‖∑ i ∈ range K, w i * χ (f i)‖ ≤ B * Real.sqrt K := by
    calc
      ∑ χ ∈ S, ‖∑ i ∈ range K, w i * χ (f i)‖
          ≤ ∑ χ ∈ S, C_of χ * Real.sqrt K := Finset.sum_le_sum fun χ hχ => h_each_le χ hχ
      _ = B * Real.sqrt K := by
          simp [B, Finset.sum_mul]
  have h_norm_bound :
      ‖(↑(Nat.totient q) : ℂ) *
          (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ)‖ ≤
      B * Real.sqrt K :=
    le_trans h_norm_le h_sum_le
  have h_norm_eq :
      ‖(↑(Nat.totient q) : ℂ) *
          (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
        ((orbitVonMangoldtTotal n K : ℝ) : ℂ)‖ =
      |(↑(Nat.totient q) : ℝ) * orbitVonMangoldtResidueSum n K q (u : ZMod q) -
          orbitVonMangoldtTotal n K| := by
    have :
        (↑(Nat.totient q) : ℂ) *
            (((orbitVonMangoldtResidueSum n K q (u : ZMod q) : ℝ) : ℂ)) -
          ((orbitVonMangoldtTotal n K : ℝ) : ℂ) =
        (((↑(Nat.totient q) : ℝ) * orbitVonMangoldtResidueSum n K q (u : ZMod q) -
            orbitVonMangoldtTotal n K : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h_real_bound :
      |(↑(Nat.totient q) : ℝ) * orbitVonMangoldtResidueSum n K q (u : ZMod q) -
          orbitVonMangoldtTotal n K| ≤
        B * Real.sqrt K := by
    rw [← h_norm_eq]
    exact h_norm_bound
  have h_scaled :
      (↑(Nat.totient q) : ℝ) *
          |orbitVonMangoldtResidueSum n K q (u : ZMod q) -
              orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        B * Real.sqrt K := by
    have h_factor :
        (↑(Nat.totient q) : ℝ) *
            (orbitVonMangoldtResidueSum n K q (u : ZMod q) -
              orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)) =
          (↑(Nat.totient q) : ℝ) * orbitVonMangoldtResidueSum n K q (u : ZMod q) -
            orbitVonMangoldtTotal n K := by
      field_simp [hφ_ne]
    have :
        |(↑(Nat.totient q) : ℝ) *
            (orbitVonMangoldtResidueSum n K q (u : ZMod q) -
              orbitVonMangoldtTotal n K / (Nat.totient q : ℝ))| ≤
          B * Real.sqrt K := by
      simpa [h_factor] using h_real_bound
    simpa [abs_mul, abs_of_pos hφ_pos] using this
  have h_final :
      |orbitVonMangoldtResidueSum n K q (u : ZMod q) -
          orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| ≤
        (B * Real.sqrt K) / (Nat.totient q : ℝ) := by
    exact (le_div_iff₀ hφ_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h_scaled)
  have h_rhs :
      (B * Real.sqrt K) / (Nat.totient q : ℝ) =
        (B / (Nat.totient q : ℝ)) * Real.sqrt K := by
    field_simp [hφ_ne]
  simpa [h_rhs] using h_final



def LowModulusVonMangoldtSqrtBridgeInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitVonMangoldtTotalErrorAt n ∧
      (OrbitVonMangoldtCharSqrtBoundAt n 4 ∧
        ResidueVonMangoldtDeweightingAt n 4 (1 : ZMod 4)) ∧
      (OrbitVonMangoldtCharSqrtBoundAt n 8 ∧
        ResidueVonMangoldtDeweightingAt n 8 (5 : ZMod 8)) ∧
      (OrbitVonMangoldtCharSqrtBoundAt n 16 ∧
        ResidueVonMangoldtDeweightingAt n 16 (5 : ZMod 16))



theorem lowResidueVonMangoldtBridgeInput_of_lowModulusVonMangoldtSqrtBridgeInput
    (hSqrt : LowModulusVonMangoldtSqrtBridgeInput) : LowResidueVonMangoldtBridgeInput := by
  intro n hn hn_odd
  obtain ⟨hTotal, h4, h8, h16⟩ := hSqrt n hn hn_odd
  refine ⟨hTotal, ?_, ?_, ?_⟩
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, h4.2⟩
    simpa using residueVonMangoldtSqrtErrorAt_of_charSqrtBoundAt n 4 (by omega)
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) h4.1 (1 : (ZMod 4)ˣ)
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, h8.2⟩
    simpa [ZMod.coe_unitOfCoprime] using
      residueVonMangoldtSqrtErrorAt_of_charSqrtBoundAt n 8 (by omega)
        (fun i => orbit_coprime_two_pow n hn_odd 3 i) h8.1
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8))
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, h16.2⟩
    simpa [ZMod.coe_unitOfCoprime] using
      residueVonMangoldtSqrtErrorAt_of_charSqrtBoundAt n 16 (by omega)
        (fun i => orbit_coprime_two_pow n hn_odd 4 i) h16.1
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16))




theorem residueExceptionalErrorAt_of_vonMangoldtBridge
    {n q : ℕ} [NeZero q] {r : ZMod q} (hq : q ≥ 2)
    (hTotal : OrbitVonMangoldtTotalErrorAt n)
    (hWeighted : ResidueVonMangoldtErrorAt n q r)
    (hDeweight : ResidueVonMangoldtDeweightingAt n q r) :
    ResidueExceptionalErrorAt n q r := by
  rcases hTotal with ⟨errT, herrT_bound, herrT_small⟩
  rcases hWeighted with ⟨errW, herrW_bound, herrW_small⟩
  rcases hDeweight with ⟨errD, herrD_bound, herrD_small⟩
  refine ⟨fun K => errD K + errW K + errT K, ?_, ?_⟩
  · intro K hK
    have hD_nonneg := (herrD_bound K hK).1
    have hW_nonneg := (herrW_bound K hK).1
    have hT_nonneg := (herrT_bound K hK).1
    refine ⟨by linarith, ?_⟩
    have hD := (herrD_bound K hK).2
    have hW := (herrW_bound K hK).2
    have hT := (herrT_bound K hK).2
    have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hphi_pos : (0 : ℝ) < Nat.totient q := by
      exact_mod_cast hphi_pos_nat
    have hphi_ge_one_nat : 1 ≤ Nat.totient q := Nat.succ_le_of_lt hphi_pos_nat
    have hphi_ge_one : (1 : ℝ) ≤ Nat.totient q := by
      exact_mod_cast hphi_ge_one_nat
    have hphi_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hphi_pos
    have hT_scaled :
        |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) -
            (K : ℝ) / (Nat.totient q : ℝ)| ≤ errT K := by
      have h_eq :
          |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| =
            |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) := by
        have hfield :
            orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ) =
              (orbitVonMangoldtTotal n K - K) / (Nat.totient q : ℝ) := by
          field_simp [hphi_ne]
        rw [hfield, abs_div, abs_of_pos hphi_pos]
      rw [h_eq]
      have hdiv_le : |orbitVonMangoldtTotal n K - K| / (Nat.totient q : ℝ) ≤
          |orbitVonMangoldtTotal n K - K| := by
        have habs_nonneg : 0 ≤ |orbitVonMangoldtTotal n K - K| := abs_nonneg _
        rw [div_le_iff₀ hphi_pos]
        nlinarith
      exact le_trans hdiv_le hT
    have htri1 :
        |(orbitResidueCount n K q r : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| ≤
          |(orbitResidueCount n K q r : ℝ) - orbitVonMangoldtResidueSum n K q r| +
            |orbitVonMangoldtResidueSum n K q r - (K : ℝ) / (Nat.totient q : ℝ)| := by
      simpa using
        (abs_sub_le (orbitResidueCount n K q r : ℝ)
          (orbitVonMangoldtResidueSum n K q r) ((K : ℝ) / (Nat.totient q : ℝ)))
    have htri2 :
        |orbitVonMangoldtResidueSum n K q r - (K : ℝ) / (Nat.totient q : ℝ)| ≤
          |orbitVonMangoldtResidueSum n K q r - orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)| +
            |orbitVonMangoldtTotal n K / (Nat.totient q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| := by
      simpa using
        (abs_sub_le (orbitVonMangoldtResidueSum n K q r)
          (orbitVonMangoldtTotal n K / (Nat.totient q : ℝ)) ((K : ℝ) / (Nat.totient q : ℝ)))
    have hmain : residueDiscrepancy n K q r ≤ errD K + errW K + errT K := by
      unfold residueDiscrepancy
      have hD' :
          |(orbitResidueCount n K q r : ℝ) - orbitVonMangoldtResidueSum n K q r| ≤ errD K := by
        simpa [abs_sub_comm] using hD
      linarith
    exact hmain
  · intro ε hε
    have hquarter_pos : ε / 4 > 0 := by
      linarith
    obtain ⟨K₀T, hK₀T⟩ := herrT_small (ε / 4) hquarter_pos
    obtain ⟨K₀W, hK₀W⟩ := herrW_small (ε / 4) hquarter_pos
    obtain ⟨K₀D, hK₀D⟩ := herrD_small (ε / 4) hquarter_pos
    refine ⟨max (max K₀T K₀W) (max K₀D 1), fun K hK => ?_⟩
    have hTK : errT K ≤ (ε / 4) * K := hK₀T K (by omega)
    have hWK : errW K ≤ (ε / 4) * K := hK₀W K (by omega)
    have hDK : errD K ≤ (ε / 4) * K := hK₀D K (by omega)
    have hsum : errD K + errW K + errT K ≤
        (ε / 4) * K + (ε / 4) * K + (ε / 4) * K := by
      linarith
    have hK_nonneg : (0 : ℝ) ≤ K := by
      positivity
    have hthreequarters :
        (ε / 4) * K + (ε / 4) * K + (ε / 4) * K ≤ ε * K := by
      nlinarith
    exact le_trans hsum hthreequarters



theorem lowResidueExceptionalErrorInput_of_lowResidueVonMangoldtBridgeInput
    (hVM : LowResidueVonMangoldtBridgeInput) : LowResidueExceptionalErrorInput := by
  intro n hn hn_odd
  obtain ⟨hTotal, h4, h8, h16⟩ := hVM n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact residueExceptionalErrorAt_of_vonMangoldtBridge (q := 4) (r := (1 : ZMod 4))
      (by omega) hTotal h4.1 h4.2
  · exact residueExceptionalErrorAt_of_vonMangoldtBridge (q := 8) (r := (5 : ZMod 8))
      (by omega) hTotal h8.1 h8.2
  · exact residueExceptionalErrorAt_of_vonMangoldtBridge (q := 16) (r := (5 : ZMod 16))
      (by omega) hTotal h16.1 h16.2



theorem lowValuationDensityInput_of_lowResidueVonMangoldtBridgeInput
    (hVM : LowResidueVonMangoldtBridgeInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowResidueVonMangoldtBridgeInput hVM)



theorem lowResidueExceptionalErrorInput_of_lowModulusVonMangoldtSqrtBridgeInput
    (hSqrt : LowModulusVonMangoldtSqrtBridgeInput) : LowResidueExceptionalErrorInput :=
  lowResidueExceptionalErrorInput_of_lowResidueVonMangoldtBridgeInput
    (lowResidueVonMangoldtBridgeInput_of_lowModulusVonMangoldtSqrtBridgeInput hSqrt)



theorem lowValuationDensityInput_of_lowModulusVonMangoldtSqrtBridgeInput
    (hSqrt : LowModulusVonMangoldtSqrtBridgeInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueVonMangoldtBridgeInput
    (lowResidueVonMangoldtBridgeInput_of_lowModulusVonMangoldtSqrtBridgeInput hSqrt)



theorem not_macroscopicCriticalExceptionalSet_of_lowResidueExceptionalErrorInput
    (hErr : LowResidueExceptionalErrorInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ MacroscopicCriticalExceptionalSet n := by
  intro n hn hn_odd hMacro
  rcases hMacro with ⟨c, hc_pos, hMacro⟩
  obtain ⟨h4, h8, h16⟩ := hErr n hn hn_odd
  have hquarter_pos : c / 4 > 0 := by linarith
  obtain ⟨K₄, hK₄⟩ := eventually_residueDiscrepancy_le_of_exceptionalError h4 (c / 4) hquarter_pos
  obtain ⟨K₈, hK₈⟩ := eventually_residueDiscrepancy_le_of_exceptionalError h8 (c / 4) hquarter_pos
  obtain ⟨K₁₆, hK₁₆⟩ := eventually_residueDiscrepancy_le_of_exceptionalError
    h16 (c / 4) hquarter_pos
  let K₀ := max K₄ (max K₈ (max K₁₆ 1))
  obtain ⟨K, hK_ge, hMacroK⟩ := hMacro K₀
  have hK_ge₄ : K ≥ K₄ := le_trans (by simp [K₀]) hK_ge
  have hK_ge₈ : K ≥ K₈ := le_trans (by simp [K₀]) hK_ge
  have hK_ge₁₆ : K ≥ K₁₆ := le_trans (by simp [K₀]) hK_ge
  have hK_ge1 : K ≥ 1 := le_trans (by simp [K₀]) hK_ge
  have hsum :
      criticalResidueDiscrepancy n K ≤ (c / 4) * K + (c / 4) * K + (c / 4) * K := by
    unfold criticalResidueDiscrepancy
    gcongr
    · exact hK₄ K hK_ge₄
    · exact hK₈ K hK_ge₈
    · exact hK₁₆ K hK_ge₁₆
  have hK_pos : (0 : ℝ) < K := by
    have hK_pos_nat : 0 < K := by
      omega
    exact_mod_cast hK_pos_nat
  have hcontr : c * (K : ℝ) ≤ (c / 4) * K + (c / 4) * K + (c / 4) * K :=
    le_trans hMacroK hsum
  nlinarith



theorem orbitResidueCount_add (n j K q : ℕ) [NeZero q] (r : ZMod q) :
    orbitResidueCount n (j + K) q r =
      orbitResidueCount n j q r + orbitResidueCount (collatzOrbit n j) K q r := by
  have hcount : ∀ (n K q : ℕ) [NeZero q] (r : ZMod q),
      (((range K).filter (fun i => (((collatzOrbit n i : ℕ) : ZMod q)) = r)).card) =
        (range K).sum (fun i => if (((collatzOrbit n i : ℕ) : ZMod q)) = r then 1 else 0) := by
    intro n K q _ r
    simp
  unfold orbitResidueCount
  rw [hcount, hcount, hcount]
  rw [Finset.sum_range_add]
  congr 2
  ext i
  rw [collatzOrbit_add]



theorem orbitResidueGeneratingPartial_one (n K q : ℕ) [NeZero q] (r : ZMod q) :
    orbitResidueGeneratingPartial n K q r 1 = orbitResidueCount n K q r := by
  unfold orbitResidueGeneratingPartial orbitResidueCount
  norm_num



theorem orbitResidueGeneratingPartial_add
    (n j K q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) :
    orbitResidueGeneratingPartial n (j + K) q r x =
      orbitResidueGeneratingPartial n j q r x +
        x ^ j * orbitResidueGeneratingPartial (collatzOrbit n j) K q r x := by
  unfold orbitResidueGeneratingPartial
  rw [Finset.sum_range_add]
  have htail :
      (∑ i ∈ range K,
          (if ((collatzOrbit n (j + i) : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ (j + i)) =
        x ^ j *
          ∑ i ∈ range K,
            (if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
              x ^ i := by
    calc
      (∑ i ∈ range K,
          (if ((collatzOrbit n (j + i) : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ (j + i))
          = ∑ i ∈ range K,
              x ^ j *
                ((if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
                  x ^ i) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [collatzOrbit_add, pow_add]
                by_cases h : (((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r)
                · simp [h, mul_comm]
                · simp [h]
      _ = x ^ j *
            ∑ i ∈ range K,
              (if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
                x ^ i := by
            rw [Finset.mul_sum]
  rw [htail]


theorem summable_orbitResidueGenerating
    (n q : ℕ) [NeZero q] (r : ZMod q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun i : ℕ =>
      (if ((collatzOrbit n i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ i) := by
  refine Summable.of_nonneg_of_le
    (fun i => ?_)
    (fun i => ?_)
    (summable_geometric_of_lt_one hx0 hx1)
  · by_cases h : (((collatzOrbit n i : ℕ) : ZMod q) = r) <;>
      simp [h, hx0, pow_nonneg]
  · by_cases h : (((collatzOrbit n i : ℕ) : ZMod q) = r) <;>
      simp [h, hx0, pow_nonneg]



theorem orbitResidueGenerating_eq_partial_add_tail
    (n j q : ℕ) [NeZero q] (r : ZMod q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    orbitResidueGenerating n q r x =
      orbitResidueGeneratingPartial n j q r x +
        x ^ j * orbitResidueGenerating (collatzOrbit n j) q r x := by
  have hf := summable_orbitResidueGenerating n q r hx0 hx1
  have htail :
      Summable (fun i : ℕ =>
        (if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ i) :=
    summable_orbitResidueGenerating (collatzOrbit n j) q r hx0 hx1
  calc
    orbitResidueGenerating n q r x
      = orbitResidueGeneratingPartial n j q r x +
          ∑' i : ℕ,
            (if ((collatzOrbit n (i + j) : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ (i + j) := by
          simpa [orbitResidueGenerating, orbitResidueGeneratingPartial, add_comm] using
            (hf.sum_add_tsum_nat_add j).symm
    _ = orbitResidueGeneratingPartial n j q r x +
          x ^ j * ∑' i : ℕ,
            (if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
              x ^ i := by
          have htail_fun :
              (fun i : ℕ =>
                (if ((collatzOrbit n (i + j) : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ (i + j)) =
                fun i : ℕ =>
                  x ^ j *
                    ((if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
                      x ^ i) := by
                funext i
                rw [Nat.add_comm i j, collatzOrbit_add, pow_add]
                by_cases h : (((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r)
                · simp [h, mul_comm]
                · simp [h]
          rw [show (∑' i : ℕ,
              (if ((collatzOrbit n (i + j) : ℕ) : ZMod q) = r then 1 else 0 : ℝ) * x ^ (i + j)) =
              ∑' i : ℕ,
                x ^ j *
                  ((if ((collatzOrbit (collatzOrbit n j) i : ℕ) : ZMod q) = r then 1 else 0 : ℝ) *
                    x ^ i) by
                rw [htail_fun]]
          rw [tsum_mul_left]
    _ = orbitResidueGeneratingPartial n j q r x +
          x ^ j * orbitResidueGenerating (collatzOrbit n j) q r x := by
          simp [orbitResidueGenerating]



theorem criticalResidueGenerating_eq_partial_add_tail
    (n j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    criticalResidueGenerating n x =
      criticalResidueGeneratingPartial n j x +
        x ^ j * criticalResidueGenerating (collatzOrbit n j) x := by
  unfold criticalResidueGenerating criticalResidueGeneratingPartial
  rw [orbitResidueGenerating_eq_partial_add_tail n j 4 (1 : ZMod 4) hx0 hx1,
    orbitResidueGenerating_eq_partial_add_tail n j 8 (5 : ZMod 8) hx0 hx1,
    orbitResidueGenerating_eq_partial_add_tail n j 16 (5 : ZMod 16) hx0 hx1]
  ring




theorem criticalResidueAbelMean_eq_prefix_add_tail
    (n j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    criticalResidueAbelMean n x =
      (1 - x) * criticalResidueGeneratingPartial n j x +
        x ^ j * criticalResidueAbelMean (collatzOrbit n j) x := by
  unfold criticalResidueAbelMean
  rw [criticalResidueGenerating_eq_partial_add_tail n j hx0 hx1]
  ring



theorem orbitValCount_add (n j K k : ℕ) :
    orbitValCount n (j + K) k =
      orbitValCount n j k + orbitValCount (collatzOrbit n j) K k := by
  unfold orbitValCount
  rw [Finset.sum_range_add]
  congr 2
  ext i
  rw [collatzOrbit_add]



theorem residueDiscrepancy_tail_le (n j K q : ℕ) [NeZero q] (r : ZMod q) :
    residueDiscrepancy (collatzOrbit n j) K q r ≤
      residueDiscrepancy n (j + K) q r + residueDiscrepancy n j q r := by
  unfold residueDiscrepancy
  let A : ℝ := (orbitResidueCount n (j + K) q r : ℝ) -
    ((j + K : ℕ) : ℝ) / (Nat.totient q : ℝ)
  let B : ℝ := (orbitResidueCount n j q r : ℝ) - (j : ℝ) / (Nat.totient q : ℝ)
  have hfull : (orbitResidueCount n (j + K) q r : ℝ) =
      (orbitResidueCount n j q r : ℝ) + orbitResidueCount (collatzOrbit n j) K q r := by
    exact_mod_cast orbitResidueCount_add n j K q r
  have hrewrite :
      (orbitResidueCount (collatzOrbit n j) K q r : ℝ) -
          (K : ℝ) / (Nat.totient q : ℝ) =
        A - B := by
    dsimp [A, B]
    rw [hfull, Nat.cast_add]
    ring
  rw [hrewrite]
  have htri : |A - B| ≤ |A| + |B| := by
    simpa using (abs_sub_le A 0 B)
  simpa [A, B] using htri



theorem residueDiscrepancy_add_le (n j K q : ℕ) [NeZero q] (r : ZMod q) :
    residueDiscrepancy n (j + K) q r ≤
      residueDiscrepancy n j q r + residueDiscrepancy (collatzOrbit n j) K q r := by
  unfold residueDiscrepancy
  let A : ℝ := (orbitResidueCount n j q r : ℝ) - (j : ℝ) / (Nat.totient q : ℝ)
  let B : ℝ := (orbitResidueCount (collatzOrbit n j) K q r : ℝ) -
    (K : ℝ) / (Nat.totient q : ℝ)
  have hfull : (orbitResidueCount n (j + K) q r : ℝ) =
      (orbitResidueCount n j q r : ℝ) + orbitResidueCount (collatzOrbit n j) K q r := by
    exact_mod_cast orbitResidueCount_add n j K q r
  have hrewrite :
      (orbitResidueCount n (j + K) q r : ℝ) -
          ((j + K : ℕ) : ℝ) / (Nat.totient q : ℝ) =
        A + B := by
    dsimp [A, B]
    rw [hfull, Nat.cast_add]
    ring
  rw [hrewrite]
  have htri : |A + B| ≤ |A| + |B| := by
    simpa [sub_eq_add_neg, abs_neg] using (abs_sub_le A 0 (-B))
  simpa [A, B] using htri


theorem orbitResidueCount_le (n K q : ℕ) [NeZero q] (r : ZMod q) :
    orbitResidueCount n K q r ≤ K := by
  unfold orbitResidueCount
  simpa using
    (Finset.card_filter_le (range K)
      (fun i => (((collatzOrbit n i : ℕ) : ZMod q) = r)))



theorem criticalResidueDensitySeq_eq_sum (n K : ℕ) :
    criticalResidueDensitySeq n K =
      orbitResidueDensitySeq n 4 (1 : ZMod 4) K +
        orbitResidueDensitySeq n 8 (5 : ZMod 8) K +
          orbitResidueDensitySeq n 16 (5 : ZMod 16) K := by
  unfold criticalResidueDensitySeq criticalResidueCount orbitResidueDensitySeq
  norm_num
  ring


theorem criticalResidueCount_le_three_mul (n K : ℕ) :
    criticalResidueCount n K ≤ 3 * K := by
  unfold criticalResidueCount
  have h4 := orbitResidueCount_le n K 4 (1 : ZMod 4)
  have h8 := orbitResidueCount_le n K 8 (5 : ZMod 8)
  have h16 := orbitResidueCount_le n K 16 (5 : ZMod 16)
  omega


theorem criticalResidueDensitySeq_nonneg (n K : ℕ) :
    0 ≤ criticalResidueDensitySeq n K := by
  unfold criticalResidueDensitySeq
  positivity


theorem criticalResidueDensitySeq_le_three (n K : ℕ) :
    criticalResidueDensitySeq n K ≤ 3 := by
  unfold criticalResidueDensitySeq
  have hcount : (criticalResidueCount n (K + 1) : ℝ) ≤ (3 : ℝ) * (K + 1 : ℝ) := by
    exact_mod_cast criticalResidueCount_le_three_mul n (K + 1)
  have hden : (0 : ℝ) < K + 1 := by positivity
  have := (div_le_iff₀ hden).2 hcount
  simpa using this


theorem criticalResidueDiscrepancy_nonneg (n K : ℕ) :
    0 ≤ criticalResidueDiscrepancy n K := by
  unfold criticalResidueDiscrepancy residueDiscrepancy
  positivity



theorem criticalResidueDiscrepancy_le_six_mul (n K : ℕ) :
    criticalResidueDiscrepancy n K ≤ (6 : ℝ) * K := by
  have h4 : residueDiscrepancy n K 4 (1 : ZMod 4) ≤ (2 : ℝ) * K := by
    unfold residueDiscrepancy
    have hcount : (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ) ≤ K := by
      exact_mod_cast orbitResidueCount_le n K 4 (1 : ZMod 4)
    have hmain : (K : ℝ) / (Nat.totient 4 : ℝ) ≤ K := by
      have hK_nonneg : (0 : ℝ) ≤ K := by positivity
      have htot_nat : Nat.totient 4 = 2 := by decide
      have htot : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast htot_nat
      rw [htot]
      nlinarith
    have hmain_nonneg : 0 ≤ (K : ℝ) / (Nat.totient 4 : ℝ) := by
      positivity
    calc
      |(orbitResidueCount n K 4 (1 : ZMod 4) : ℝ) - K / (Nat.totient 4 : ℝ)|
          ≤ |(orbitResidueCount n K 4 (1 : ZMod 4) : ℝ)| + |K / (Nat.totient 4 : ℝ)| := by
              simpa using abs_sub_le (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ) 0
                (K / (Nat.totient 4 : ℝ))
      _ = (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ) + K / (Nat.totient 4 : ℝ) := by
            simp [hmain_nonneg]
      _ ≤ K + K := by linarith
      _ = (2 : ℝ) * K := by ring
  have h8 : residueDiscrepancy n K 8 (5 : ZMod 8) ≤ (2 : ℝ) * K := by
    unfold residueDiscrepancy
    have hcount : (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ) ≤ K := by
      exact_mod_cast orbitResidueCount_le n K 8 (5 : ZMod 8)
    have hmain : (K : ℝ) / (Nat.totient 8 : ℝ) ≤ K := by
      have hK_nonneg : (0 : ℝ) ≤ K := by positivity
      have htot_nat : Nat.totient 8 = 4 := by decide
      have htot : (Nat.totient 8 : ℝ) = 4 := by exact_mod_cast htot_nat
      rw [htot]
      nlinarith
    have hmain_nonneg : 0 ≤ (K : ℝ) / (Nat.totient 8 : ℝ) := by
      positivity
    calc
      |(orbitResidueCount n K 8 (5 : ZMod 8) : ℝ) - K / (Nat.totient 8 : ℝ)|
          ≤ |(orbitResidueCount n K 8 (5 : ZMod 8) : ℝ)| + |K / (Nat.totient 8 : ℝ)| := by
              simpa using abs_sub_le (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ) 0
                (K / (Nat.totient 8 : ℝ))
      _ = (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ) + K / (Nat.totient 8 : ℝ) := by
            simp [hmain_nonneg]
      _ ≤ K + K := by linarith
      _ = (2 : ℝ) * K := by ring
  have h16 : residueDiscrepancy n K 16 (5 : ZMod 16) ≤ (2 : ℝ) * K := by
    unfold residueDiscrepancy
    have hcount : (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ) ≤ K := by
      exact_mod_cast orbitResidueCount_le n K 16 (5 : ZMod 16)
    have hmain : (K : ℝ) / (Nat.totient 16 : ℝ) ≤ K := by
      have hK_nonneg : (0 : ℝ) ≤ K := by positivity
      have htot_nat : Nat.totient 16 = 8 := by decide
      have htot : (Nat.totient 16 : ℝ) = 8 := by exact_mod_cast htot_nat
      rw [htot]
      nlinarith
    have hmain_nonneg : 0 ≤ (K : ℝ) / (Nat.totient 16 : ℝ) := by
      positivity
    calc
      |(orbitResidueCount n K 16 (5 : ZMod 16) : ℝ) - K / (Nat.totient 16 : ℝ)|
          ≤ |(orbitResidueCount n K 16 (5 : ZMod 16) : ℝ)| + |K / (Nat.totient 16 : ℝ)| := by
              simpa using abs_sub_le (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ) 0
                (K / (Nat.totient 16 : ℝ))
      _ = (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ) + K / (Nat.totient 16 : ℝ) := by
            simp [hmain_nonneg]
      _ ≤ K + K := by linarith
      _ = (2 : ℝ) * K := by ring
  unfold criticalResidueDiscrepancy
  linarith


theorem criticalVonMangoldtDeweightingDiscrepancy_nonneg (n K : ℕ) :
    0 ≤ criticalVonMangoldtDeweightingDiscrepancy n K := by
  unfold criticalVonMangoldtDeweightingDiscrepancy
  positivity



theorem criticalResidueDiscrepancy_tail_le (n j K : ℕ) :
    criticalResidueDiscrepancy (collatzOrbit n j) K ≤
      criticalResidueDiscrepancy n (j + K) + criticalResidueDiscrepancy n j := by
  have h4 := residueDiscrepancy_tail_le n j K 4 (1 : ZMod 4)
  have h8 := residueDiscrepancy_tail_le n j K 8 (5 : ZMod 8)
  have h16 := residueDiscrepancy_tail_le n j K 16 (5 : ZMod 16)
  unfold criticalResidueDiscrepancy
  linarith



theorem criticalResidueDiscrepancy_add_le (n j K : ℕ) :
    criticalResidueDiscrepancy n (j + K) ≤
      criticalResidueDiscrepancy n j + criticalResidueDiscrepancy (collatzOrbit n j) K := by
  have h4 := residueDiscrepancy_add_le n j K 4 (1 : ZMod 4)
  have h8 := residueDiscrepancy_add_le n j K 8 (5 : ZMod 8)
  have h16 := residueDiscrepancy_add_le n j K 16 (5 : ZMod 16)
  unfold criticalResidueDiscrepancy
  linarith



theorem macroscopicCriticalExceptionalSet_of_tail (n j : ℕ)
    (hTail : MacroscopicCriticalExceptionalSet (collatzOrbit n j)) :
    MacroscopicCriticalExceptionalSet n := by
  rcases hTail with ⟨c, hc_pos, hTail⟩
  let B := criticalResidueDiscrepancy n j
  refine ⟨c / 4, by linarith, ?_⟩
  intro L₀
  let N : ℕ := Nat.ceil (4 * B / c) + 1
  obtain ⟨K, hK_ge, hTailK⟩ := hTail (max L₀ (max j N))
  refine ⟨j + K, by omega, ?_⟩
  have hK_ge_j : j ≤ K := le_trans (by exact le_max_left j N)
    (le_trans (by exact le_max_right L₀ (max j N)) hK_ge)
  have hK_ge_N : N ≤ K := le_trans (by exact le_max_right j N)
    (le_trans (by exact le_max_right L₀ (max j N)) hK_ge)
  have hN_lt : 4 * B / c < (N : ℝ) := by
    have hle : 4 * B / c ≤ (Nat.ceil (4 * B / c) : ℝ) := Nat.le_ceil (4 * B / c)
    have hlt' : (Nat.ceil (4 * B / c) : ℝ) < N := by
      simp [N]
    linarith
  have hKN : (N : ℝ) ≤ K := by
    exact_mod_cast hK_ge_N
  have hB_small : B ≤ (c / 4) * K := by
    have hNK : 4 * B / c < (K : ℝ) := lt_of_lt_of_le hN_lt hKN
    have h1 : 4 * B < c * K := by
      have := (div_lt_iff₀ hc_pos).mp hNK
      linarith
    linarith
  have hshift := criticalResidueDiscrepancy_tail_le n j K
  have hfull_ge : c * K - B ≤ criticalResidueDiscrepancy n (j + K) := by
    linarith
  have hmainK : (c / 2) * K ≤ criticalResidueDiscrepancy n (j + K) := by
    nlinarith [hfull_ge, hB_small]
  have hJK : ((j + K : ℕ) : ℝ) ≤ 2 * K := by
    rw [Nat.cast_add]
    have : (j : ℝ) ≤ K := by
      exact_mod_cast hK_ge_j
    linarith
  have htarget : (c / 4) * ((j + K : ℕ) : ℝ) ≤ (c / 2) * K := by
    nlinarith
  exact le_trans htarget hmainK



theorem eventually_criticalResidueDiscrepancy_le_of_not_macroscopicCriticalExceptionalSet
    (n : ℕ) (hNo : ¬ MacroscopicCriticalExceptionalSet n) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, criticalResidueDiscrepancy n K ≤ ε * K := by
  intro ε hε
  by_contra hFail
  push Not at hFail
  apply hNo
  refine ⟨ε, hε, ?_⟩
  intro K₀
  obtain ⟨K, hK, hbad⟩ := hFail K₀
  exact ⟨K, hK, by linarith⟩



theorem criticalResidueExceptionalErrorInput_of_not_macroscopicCriticalExceptionalSet
    (n : ℕ) (hNo : ¬ MacroscopicCriticalExceptionalSet n) :
    ResidueExceptionalErrorAt n 4 (1 : ZMod 4) ∧
      ResidueExceptionalErrorAt n 8 (5 : ZMod 8) ∧
      ResidueExceptionalErrorAt n 16 (5 : ZMod 16) := by
  have hEventually :=
    eventually_criticalResidueDiscrepancy_le_of_not_macroscopicCriticalExceptionalSet n hNo
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨criticalResidueDiscrepancy n, ?_, hEventually⟩
    intro K hK
    refine ⟨criticalResidueDiscrepancy_nonneg n K, ?_⟩
  · unfold criticalResidueDiscrepancy
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    linarith
  · unfold criticalResidueDiscrepancy
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    linarith
  · unfold criticalResidueDiscrepancy
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    linarith



theorem criticalValuationDensities_of_not_macroscopicCriticalExceptionalSet
    (n : ℕ) (hNo : ¬ MacroscopicCriticalExceptionalSet n) :
    ValuationDensityAt n 2 ∧ ValuationDensityAt n 3 ∧ ValuationDensityAt n 4 := by
  obtain ⟨h4, h8, h16⟩ :=
    criticalResidueExceptionalErrorInput_of_not_macroscopicCriticalExceptionalSet n hNo
  refine ⟨?_, ?_, ?_⟩
  · exact valuationDensityAt_of_twoPowDivisibility n 2 (by omega)
      (divisibilityDensityAt_of_residueDensity n 4 (by decide) 1 (by decide)
        (residueDensityAt_of_exceptionalError h4))
  · exact valuationDensityAt_of_twoPowDivisibility n 3 (by omega)
      (divisibilityDensityAt_of_residueDensity n 8 (by decide) 5 (by decide)
        (residueDensityAt_of_exceptionalError h8))
  · exact valuationDensityAt_of_twoPowDivisibility n 4 (by omega)
      (divisibilityDensityAt_of_residueDensity n 16 (by decide) 5 (by decide)
        (residueDensityAt_of_exceptionalError h16))



theorem density_avgVal_lower_of_criticalValuationDensities
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (h₂ : ValuationDensityAt n 2) (h₃ : ValuationDensityAt n 3) (h₄ : ValuationDensityAt n 4) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, avgPadicVal n K > 7 / 4 := by
  have hε : (0 : ℝ) < 1 / 64 := by
    norm_num
  obtain ⟨K₂, hK₂⟩ := h₂ (1 / 64) hε
  obtain ⟨K₃, hK₃⟩ := h₃ (1 / 64) hε
  obtain ⟨K₄, hK₄⟩ := h₄ (1 / 64) hε
  refine ⟨max (max K₂ (max K₃ K₄)) 1, fun K hK => ?_⟩
  have hK_pos : (K : ℝ) > 0 := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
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
    have h := hc₂
    rw [gt_iff_lt] at h ⊢
    rwa [lt_div_iff₀ hK_pos] at h
  have hc₃_val : (orbitValCount n K 3 : ℝ) > (1 / 4 - 1 / 64) * K := by
    have h := hc₃
    rw [gt_iff_lt] at h ⊢
    rwa [lt_div_iff₀ hK_pos] at h
  have hc₄_val : (orbitValCount n K 4 : ℝ) > (1 / 8 - 1 / 64) * K := by
    have h := hc₄
    rw [gt_iff_lt] at h ⊢
    rwa [lt_div_iff₀ hK_pos] at h
  have h_lc := totalVal_ge_four_counts n K
  have h_c1 := orbitValCount_one_eq n K (by omega) hn_odd
  have h_lc_real : (totalVal n K : ℝ) ≥
      K + (orbitValCount n K 2 : ℝ) + (orbitValCount n K 3 : ℝ) +
        (orbitValCount n K 4 : ℝ) := by
    have : totalVal n K ≥ K + orbitValCount n K 2 + orbitValCount n K 3 +
        orbitValCount n K 4 := by
      have := h_lc
      have := h_c1
      omega
    exact_mod_cast this
  have havg : avgPadicVal n K = (totalVal n K : ℝ) / K := by
    unfold avgPadicVal
    simp [totalVal]
  rw [havg]
  have h_total : (totalVal n K : ℝ) > (117 / 64) * K := by
    have : (1 / 2 - 1 / 64) + (1 / 4 - 1 / 64) + (1 / 8 - 1 / 64) = (53 : ℝ) / 64 := by
      ring
    nlinarith
  rw [gt_iff_lt, lt_div_iff₀ hK_pos]
  nlinarith



theorem orbit_descends_of_not_macroscopicCriticalExceptionalSet
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hNo : ¬ MacroscopicCriticalExceptionalSet n) :
    ∃ K : ℕ, collatzOrbit n K < n := by
  obtain ⟨h₂, h₃, h₄⟩ := criticalValuationDensities_of_not_macroscopicCriticalExceptionalSet n hNo
  obtain ⟨K₀, hK₀⟩ :=
    density_avgVal_lower_of_criticalValuationDensities n hn hn_odd h₂ h₃ h₄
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
    have hK₁_ge1 : K₁ ≥ 1 := by
      omega
    have h_ge3_K₁ : ∀ i, i < K₁ → collatzOrbit n i ≥ 3 := by
      intro i hi
      exact h_ge3 i (by omega)
    have h_avg : avgPadicVal n K₁ > 7 / 4 := hK₀ K₁ (by omega)
    have h_tv_lb : 4 * totalVal n K₁ ≥ 7 * K₁ + 1 :=
      totalVal_lower_bound n K₁ hK₁_ge1 h_avg
    have h_dom : 3 ^ K₁ * 2 ^ totalVal n K₁ > 10 ^ K₁ :=
      three_two_dominates_ten K₁ (totalVal n K₁) h_tv_lb
    have h_bound : 3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ ≤ 10 ^ K₁ * n :=
      orbit_H_bound n K₁ (by omega) hn_odd h_ge3_K₁
    have h_orbit_lt : collatzOrbit n K₁ < n := by
      by_contra h_ge
      push Not at h_ge
      have h1 :
          3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤
            3 ^ K₁ * 2 ^ totalVal n K₁ * collatzOrbit n K₁ :=
        Nat.mul_le_mul_left _ h_ge
      have h2 : 3 ^ K₁ * 2 ^ totalVal n K₁ * n ≤ 10 ^ K₁ * n := by
        linarith
      have h3 : 3 ^ K₁ * 2 ^ totalVal n K₁ ≤ 10 ^ K₁ :=
        Nat.le_of_mul_le_mul_right h2 (by omega)
      linarith
    exact ⟨K₁, h_orbit_lt⟩



theorem lowValuationDensityInput_of_lowResidueSqrtErrorInput
    (hErr : LowResidueSqrtErrorInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_residueEquidistributionInput
    (lowResidueEquidistributionInput_of_lowResidueSqrtErrorInput hErr)



theorem residueDensityAt_of_charCancellationAt
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (q : ℕ) [NeZero q] (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hCharAt : OrbitCharCancellationAt n q)
    (r : ZMod q) (hr : r = -((3 : ℕ) : ZMod q)⁻¹) :
    ResidueDensityAt n q r := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := orbit_div_equidist_of_charCancellationAt
    n hn hn_odd q hq h3 hcop hCharAt ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ K hK
  rw [orbitDivCount_eq_filter n K q h3] at h
  simpa [orbitResidueCount, hr] using h



theorem residueDensityAt_of_charSum
    (hChar : CharSumCancellationInput)
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (q : ℕ) [NeZero q] (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (r : ZMod q) (hr : r = -((3 : ℕ) : ZMod q)⁻¹) :
    ResidueDensityAt n q r :=
  residueDensityAt_of_charCancellationAt n hn hn_odd q hq h3 hcop
    (fun χ hχ ε hε => hChar n hn hn_odd q hq χ hχ ε hε) r hr



theorem residueSqrtErrorAt_of_charSqrtBoundAt
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (q : ℕ) [NeZero q] (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hSqrtAt : OrbitCharSqrtBoundAt n q)
    (r : ZMod q) (hr : r = -((3 : ℕ) : ZMod q)⁻¹) :
    ResidueSqrtErrorAt n q r := by
  obtain ⟨C, hC_nonneg, hCbound⟩ := orbit_div_sqrtError_of_charSqrtBoundAt
    n hn hn_odd q hq h3 hcop hSqrtAt
  refine ⟨C, hC_nonneg, fun K hK => ?_⟩
  have h := hCbound K hK
  rw [orbitDivCount_eq_filter n K q h3] at h
  simpa [orbitResidueCount, hr] using h



def LowModulusCharCancellationInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitCharCancellationAt n 4 ∧
    OrbitCharCancellationAt n 8 ∧
    OrbitCharCancellationAt n 16



def LowModulusSqrtBoundInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitCharSqrtBoundAt n 4 ∧
    OrbitCharSqrtBoundAt n 8 ∧
    OrbitCharSqrtBoundAt n 16



theorem lowModulusCharCancellationInput_of_sqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : LowModulusCharCancellationInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hSqrt n hn hn_odd
  refine ⟨orbitCharCancellationAt_of_sqrtBound h4,
    orbitCharCancellationAt_of_sqrtBound h8,
    orbitCharCancellationAt_of_sqrtBound h16⟩



theorem lowResidueEquidistributionInput_of_lowModulusCharCancellationInput
    (hChar : LowModulusCharCancellationInput) : LowResidueEquidistributionInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hChar n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact residueDensityAt_of_charCancellationAt n hn hn_odd 4 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) h4 1 (by decide)
  · exact residueDensityAt_of_charCancellationAt n hn hn_odd 8 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 3 i) h8 5 (by decide)
  · exact residueDensityAt_of_charCancellationAt n hn hn_odd 16 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 4 i) h16 5 (by decide)



theorem lowValuationDensityInput_of_lowModulusCharCancellationInput
    (hChar : LowModulusCharCancellationInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_residueEquidistributionInput
    (lowResidueEquidistributionInput_of_lowModulusCharCancellationInput hChar)



theorem lowResidueSqrtErrorInput_of_lowModulusSqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : LowResidueSqrtErrorInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hSqrt n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact residueSqrtErrorAt_of_charSqrtBoundAt n hn hn_odd 4 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) h4 1 (by decide)
  · exact residueSqrtErrorAt_of_charSqrtBoundAt n hn hn_odd 8 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 3 i) h8 5 (by decide)
  · exact residueSqrtErrorAt_of_charSqrtBoundAt n hn hn_odd 16 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 4 i) h16 5 (by decide)



theorem lowResidueSqrtErrorInput_of_lowModulusCriticalFourierSqrtInput
    (hFourier : LowModulusCriticalFourierSqrtInput) : LowResidueSqrtErrorInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hFourier n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · simpa using
      residueSqrtErrorAt_of_fourierSqrtBoundAt n 4 (by omega)
        (fun i => orbit_coprime_two_pow n hn_odd 2 i) (1 : (ZMod 4)ˣ) h4
  · simpa [ZMod.coe_unitOfCoprime] using
      residueSqrtErrorAt_of_fourierSqrtBoundAt n 8 (by omega)
        (fun i => orbit_coprime_two_pow n hn_odd 3 i)
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) h8
  · simpa [ZMod.coe_unitOfCoprime] using
      residueSqrtErrorAt_of_fourierSqrtBoundAt n 16 (by omega)
        (fun i => orbit_coprime_two_pow n hn_odd 4 i)
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) h16



theorem lowResidueExceptionalErrorInput_of_lowModulusCriticalFourierSqrtInput
    (hFourier : LowModulusCriticalFourierSqrtInput) : LowResidueExceptionalErrorInput :=
  lowResidueExceptionalErrorInput_of_lowResidueSqrtErrorInput
    (lowResidueSqrtErrorInput_of_lowModulusCriticalFourierSqrtInput hFourier)



theorem lowValuationDensityInput_of_lowModulusCriticalFourierSqrtInput
    (hFourier : LowModulusCriticalFourierSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowModulusCriticalFourierSqrtInput hFourier)



theorem lowModulusCriticalFourierSqrtInput_of_lowModulusSqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : LowModulusCriticalFourierSqrtInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hSqrt n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact orbitResidueFourierSqrtBoundAt_of_charSqrtBoundAt (1 : (ZMod 4)ˣ) h4
  · exact orbitResidueFourierSqrtBoundAt_of_charSqrtBoundAt
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) h8
  · exact orbitResidueFourierSqrtBoundAt_of_charSqrtBoundAt
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) h16



theorem lowModulusCriticalCenteredFourierSqrtInput_of_lowModulusCenteredVonMangoldtSqrtInput
    (hCentered : LowModulusCenteredVonMangoldtSqrtInput) :
    LowModulusCriticalCenteredFourierSqrtInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hCentered n hn hn_odd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact orbitVonMangoldtTotalSqrtErrorAt_of_centeredCharSqrtBoundAt n 4
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) h4
  · exact orbitCenteredResidueFourierSqrtBoundAt_of_centeredCharSqrtBoundAt
      (1 : (ZMod 4)ˣ) h4
  · exact orbitCenteredResidueFourierSqrtBoundAt_of_centeredCharSqrtBoundAt
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) h8
  · exact orbitCenteredResidueFourierSqrtBoundAt_of_centeredCharSqrtBoundAt
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) h16



def LowModulusCriticalHybridFourierSqrtInput : Prop :=
  LowModulusCriticalFourierSqrtInput ∧ LowModulusCriticalCenteredFourierSqrtInput



def LowModulusCriticalCountSqrtInput : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
    OrbitVonMangoldtTotalSqrtErrorAt n ∧
      (ResidueSqrtErrorAt n 4 (1 : ZMod 4) ∧
        ResidueVonMangoldtDeweightingSqrtErrorAt n 4 (1 : ZMod 4)) ∧
      (ResidueSqrtErrorAt n 8 (5 : ZMod 8) ∧
        ResidueVonMangoldtDeweightingSqrtErrorAt n 8 (5 : ZMod 8)) ∧
      (ResidueSqrtErrorAt n 16 (5 : ZMod 16) ∧
        ResidueVonMangoldtDeweightingSqrtErrorAt n 16 (5 : ZMod 16))



theorem criticalCountSqrtInput_of_lowModulusCriticalCountSqrtInput
    (hCount : LowModulusCriticalCountSqrtInput) : CriticalCountSqrtInput := by
  intro n hn hn_odd
  obtain ⟨hTotal, h4, h8, h16⟩ := hCount n hn hn_odd
  refine ⟨hTotal, ?_, ?_⟩
  · rcases h4.1 with ⟨C4, hC4_nonneg, hC4⟩
    rcases h8.1 with ⟨C8, hC8_nonneg, hC8⟩
    rcases h16.1 with ⟨C16, hC16_nonneg, hC16⟩
    refine ⟨C4 + C8 + C16, by linarith, ?_⟩
    intro K hK
    have h4' : residueDiscrepancy n K 4 (1 : ZMod 4) ≤ C4 * Real.sqrt K := by
      simpa [residueDiscrepancy] using hC4 K hK
    have h8' : residueDiscrepancy n K 8 (5 : ZMod 8) ≤ C8 * Real.sqrt K := by
      simpa [residueDiscrepancy] using hC8 K hK
    have h16' : residueDiscrepancy n K 16 (5 : ZMod 16) ≤ C16 * Real.sqrt K := by
      simpa [residueDiscrepancy] using hC16 K hK
    unfold criticalResidueDiscrepancy
    linarith
  · rcases h4.2 with ⟨D4, hD4_nonneg, hD4⟩
    rcases h8.2 with ⟨D8, hD8_nonneg, hD8⟩
    rcases h16.2 with ⟨D16, hD16_nonneg, hD16⟩
    refine ⟨D4 + D8 + D16, by linarith, ?_⟩
    intro K hK
    unfold criticalVonMangoldtDeweightingDiscrepancy
    linarith [hD4 K hK, hD8 K hK, hD16 K hK]



theorem lowModulusCriticalHybridFourierSqrtInput_of_hybridInput
    (hSqrt : LowModulusSqrtBoundInput)
    (hCentered : LowModulusCenteredVonMangoldtSqrtInput) :
    LowModulusCriticalHybridFourierSqrtInput :=
  ⟨ lowModulusCriticalFourierSqrtInput_of_lowModulusSqrtBoundInput hSqrt,
    lowModulusCriticalCenteredFourierSqrtInput_of_lowModulusCenteredVonMangoldtSqrtInput
      hCentered ⟩



theorem lowModulusCriticalCountSqrtInput_of_lowModulusCriticalHybridFourierSqrtInput
    (hHybrid : LowModulusCriticalHybridFourierSqrtInput) : LowModulusCriticalCountSqrtInput := by
  rcases hHybrid with ⟨hRaw, hCentered⟩
  intro n hn hn_odd
  obtain ⟨hTotal, hC4, hC8, hC16⟩ := hCentered n hn hn_odd
  obtain ⟨hR4, hR8, hR16⟩ :=
    lowResidueSqrtErrorInput_of_lowModulusCriticalFourierSqrtInput hRaw n hn hn_odd
  refine ⟨hTotal, ?_, ?_, ?_⟩
  · refine ⟨hR4, ?_⟩
    exact residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
      n 4 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 2 i)
      (1 : (ZMod 4)ˣ) hTotal hC4
  · refine ⟨hR8, ?_⟩
    simpa [ZMod.coe_unitOfCoprime] using
      residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
        n 8 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 3 i)
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) hTotal hC8
  · refine ⟨hR16, ?_⟩
    simpa [ZMod.coe_unitOfCoprime] using
      residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
        n 16 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 4 i)
        (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) hTotal hC16



theorem lowModulusCriticalCountSqrtInput_of_hybridInput
    (hSqrt : LowModulusSqrtBoundInput)
    (hCentered : LowModulusCenteredVonMangoldtSqrtInput) :
    LowModulusCriticalCountSqrtInput :=
  lowModulusCriticalCountSqrtInput_of_lowModulusCriticalHybridFourierSqrtInput
    (lowModulusCriticalHybridFourierSqrtInput_of_hybridInput hSqrt hCentered)



theorem lowResidueDeweightingInput_of_lowModulusCriticalCenteredFourierSqrtInput
    (hCentered : LowModulusCriticalCenteredFourierSqrtInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
      ResidueVonMangoldtDeweightingAt n 4 (1 : ZMod 4) ∧
      ResidueVonMangoldtDeweightingAt n 8 (5 : ZMod 8) ∧
      ResidueVonMangoldtDeweightingAt n 16 (5 : ZMod 16) := by
  intro n hn hn_odd
  obtain ⟨hTotal, h4, h8, h16⟩ := hCentered n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact residueVonMangoldtDeweightingAt_of_sqrtError
      (residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
        n 4 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 2 i)
        (1 : (ZMod 4)ˣ) hTotal h4)
  · exact residueVonMangoldtDeweightingAt_of_sqrtError
      (by
        simpa [ZMod.coe_unitOfCoprime] using
          residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
            n 8 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 3 i)
            (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) hTotal h8)
  · exact residueVonMangoldtDeweightingAt_of_sqrtError
      (by
        simpa [ZMod.coe_unitOfCoprime] using
          residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
            n 16 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 4 i)
            (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) hTotal h16)



theorem lowResidueVonMangoldtBridgeInput_of_lowModulusCriticalHybridFourierSqrtInput
    (hHybrid : LowModulusCriticalHybridFourierSqrtInput) : LowResidueVonMangoldtBridgeInput := by
  rcases hHybrid with ⟨hRaw, hCentered⟩
  intro n hn hn_odd
  obtain ⟨hTotal, _, _, _⟩ := hCentered n hn hn_odd
  obtain ⟨hR4, hR8, hR16⟩ :=
    lowResidueSqrtErrorInput_of_lowModulusCriticalFourierSqrtInput hRaw n hn hn_odd
  obtain ⟨hD4, hD8, hD16⟩ :=
    lowResidueDeweightingInput_of_lowModulusCriticalCenteredFourierSqrtInput
      hCentered n hn hn_odd
  refine ⟨orbitVonMangoldtTotalErrorAt_of_sqrtError hTotal, ?_, ?_, ?_⟩
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, hD4⟩
    exact residueVonMangoldtSqrtErrorAt_of_deweighting_and_raw_and_totalSqrt
      (q := 4) (r := (1 : ZMod 4)) (by omega)
      (by
        simpa using
          residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
            n 4 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 2 i)
            (1 : (ZMod 4)ˣ) hTotal ((hCentered n hn hn_odd).2.1))
      hR4 hTotal
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, hD8⟩
    exact residueVonMangoldtSqrtErrorAt_of_deweighting_and_raw_and_totalSqrt
      (q := 8) (r := (5 : ZMod 8)) (by omega)
      (by
        simpa [ZMod.coe_unitOfCoprime] using
          residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
            n 8 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 3 i)
            (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8))
            hTotal ((hCentered n hn hn_odd).2.2.1))
      hR8 hTotal
  · refine ⟨residueVonMangoldtErrorAt_of_sqrtError ?_, hD16⟩
    exact residueVonMangoldtSqrtErrorAt_of_deweighting_and_raw_and_totalSqrt
      (q := 16) (r := (5 : ZMod 16)) (by omega)
      (by
        simpa [ZMod.coe_unitOfCoprime] using
          residueVonMangoldtDeweightingSqrtErrorAt_of_centeredFourierSqrtBoundAt
            n 16 (by omega) (fun i => orbit_coprime_two_pow n hn_odd 4 i)
            (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16))
            hTotal ((hCentered n hn hn_odd).2.2.2))
      hR16 hTotal



theorem lowValuationDensityInput_of_lowModulusCriticalHybridFourierSqrtInput
    (hHybrid : LowModulusCriticalHybridFourierSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueVonMangoldtBridgeInput
    (lowResidueVonMangoldtBridgeInput_of_lowModulusCriticalHybridFourierSqrtInput hHybrid)



theorem lowModulusCriticalCountSqrtInput_of_criticalCountSqrtInput
    (hCrit : CriticalCountSqrtInput) : LowModulusCriticalCountSqrtInput := by
  intro n hn hn_odd
  obtain ⟨hTotal, hRaw, hDeweight⟩ := hCrit n hn hn_odd
  rcases hRaw with ⟨Cr, hCr_nonneg, hCr⟩
  rcases hDeweight with ⟨Cd, hCd_nonneg, hCd⟩
  refine ⟨hTotal, ?_, ?_, ?_⟩
  · refine ⟨⟨Cr, hCr_nonneg, ?_⟩, ⟨Cd, hCd_nonneg, ?_⟩⟩
    · intro K hK
      have hsum := hCr K hK
      unfold criticalResidueDiscrepancy at hsum
      have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
        unfold residueDiscrepancy
        positivity
      have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
        unfold residueDiscrepancy
        positivity
      have hmain : residueDiscrepancy n K 4 (1 : ZMod 4) ≤ Cr * Real.sqrt K := by
        linarith
      simpa [residueDiscrepancy] using hmain
    · intro K hK
      unfold criticalVonMangoldtDeweightingDiscrepancy at hCd
      have hsum := hCd K hK
      have h8 :
          0 ≤ |orbitVonMangoldtResidueSum n K 8 (5 : ZMod 8) -
              (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ)| := abs_nonneg _
      have h16 :
          0 ≤ |orbitVonMangoldtResidueSum n K 16 (5 : ZMod 16) -
              (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ)| := abs_nonneg _
      linarith
  · refine ⟨⟨Cr, hCr_nonneg, ?_⟩, ⟨Cd, hCd_nonneg, ?_⟩⟩
    · intro K hK
      have hsum := hCr K hK
      unfold criticalResidueDiscrepancy at hsum
      have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
        unfold residueDiscrepancy
        positivity
      have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
        unfold residueDiscrepancy
        positivity
      have hmain : residueDiscrepancy n K 8 (5 : ZMod 8) ≤ Cr * Real.sqrt K := by
        linarith
      simpa [residueDiscrepancy] using hmain
    · intro K hK
      unfold criticalVonMangoldtDeweightingDiscrepancy at hCd
      have hsum := hCd K hK
      have h4 :
          0 ≤ |orbitVonMangoldtResidueSum n K 4 (1 : ZMod 4) -
              (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ)| := abs_nonneg _
      have h16 :
          0 ≤ |orbitVonMangoldtResidueSum n K 16 (5 : ZMod 16) -
              (orbitResidueCount n K 16 (5 : ZMod 16) : ℝ)| := abs_nonneg _
      linarith
  · refine ⟨⟨Cr, hCr_nonneg, ?_⟩, ⟨Cd, hCd_nonneg, ?_⟩⟩
    · intro K hK
      have hsum := hCr K hK
      unfold criticalResidueDiscrepancy at hsum
      have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
        unfold residueDiscrepancy
        positivity
      have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
        unfold residueDiscrepancy
        positivity
      have hmain : residueDiscrepancy n K 16 (5 : ZMod 16) ≤ Cr * Real.sqrt K := by
        linarith
      simpa [residueDiscrepancy] using hmain
    · intro K hK
      unfold criticalVonMangoldtDeweightingDiscrepancy at hCd
      have hsum := hCd K hK
      have h4 :
          0 ≤ |orbitVonMangoldtResidueSum n K 4 (1 : ZMod 4) -
              (orbitResidueCount n K 4 (1 : ZMod 4) : ℝ)| := abs_nonneg _
      have h8 :
          0 ≤ |orbitVonMangoldtResidueSum n K 8 (5 : ZMod 8) -
              (orbitResidueCount n K 8 (5 : ZMod 8) : ℝ)| := abs_nonneg _
      linarith



theorem lowValuationDensityInput_of_lowModulusCriticalCountSqrtInput
    (hCount : LowModulusCriticalCountSqrtInput) : LowValuationDensityInput := by
  have hRaw : LowResidueSqrtErrorInput := by
    intro n hn hn_odd
    obtain ⟨_, h4, h8, h16⟩ := hCount n hn hn_odd
    exact ⟨h4.1, h8.1, h16.1⟩
  exact lowValuationDensityInput_of_lowResidueSqrtErrorInput hRaw



theorem lowValuationDensityInput_of_criticalCountSqrtInput
    (hCrit : CriticalCountSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusCriticalCountSqrtInput
    (lowModulusCriticalCountSqrtInput_of_criticalCountSqrtInput hCrit)



theorem criticalResidueSqrtInput_of_criticalCountSqrtInput
    (hCrit : CriticalCountSqrtInput) : CriticalResidueSqrtInput := by
  intro n hn hn_odd
  exact (hCrit n hn hn_odd).2.1


theorem criticalResidueSqrtErrorAt_of_boundedErrorAt
    {n : ℕ} (hBound : CriticalResidueBoundedErrorAt n) : CriticalResidueSqrtErrorAt n := by
  rcases hBound with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro K hK
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt K := by
    have hK_ge_one : (1 : ℝ) ≤ K := by
      exact_mod_cast hK
    simpa using hK_ge_one
  have hmul : C ≤ C * Real.sqrt K := by
    have : C * (1 : ℝ) ≤ C * Real.sqrt K := by
      gcongr
    simpa using this
  exact le_trans (hC K hK) hmul



theorem criticalResidueSqrtInput_of_eventualCriticalResidueSqrtInput
    (hEventual : EventualCriticalResidueSqrtInput) : CriticalResidueSqrtInput := by
  intro n hn hn_odd
  obtain ⟨j, hTail⟩ := hEventual n hn hn_odd
  rcases hTail with ⟨Ct, hCt_nonneg, hCt⟩
  let C : ℝ := (6 : ℝ) * j + criticalResidueDiscrepancy n j + Ct
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hj_nonneg : 0 ≤ criticalResidueDiscrepancy n j :=
      criticalResidueDiscrepancy_nonneg n j
    positivity
  refine ⟨C, hC_nonneg, ?_⟩
  intro K hK
  have hsqrt_nonneg : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt K := by
    have hK_ge_one : (1 : ℝ) ≤ K := by
      exact_mod_cast hK
    simpa using hK_ge_one
  by_cases hKj : K ≤ j
  · have hK_le_j : (K : ℝ) ≤ j := by
      exact_mod_cast hKj
    have hprefix : criticalResidueDiscrepancy n K ≤ (6 : ℝ) * j := by
      have hlin := criticalResidueDiscrepancy_le_six_mul n K
      linarith
    have hC_ge : (6 : ℝ) * j ≤ C := by
      dsimp [C]
      have hj_nonneg : 0 ≤ criticalResidueDiscrepancy n j :=
        criticalResidueDiscrepancy_nonneg n j
      linarith
    have hC_mul : C ≤ C * Real.sqrt K := by
      have : C * (1 : ℝ) ≤ C * Real.sqrt K := by
        gcongr
      simpa using this
    exact le_trans hprefix (le_trans hC_ge hC_mul)
  · have hK_ge_j : j ≤ K := Nat.le_of_lt (Nat.lt_of_not_ge hKj)
    have htail_index : 1 ≤ K - j := by
      omega
    have hsplit :
        criticalResidueDiscrepancy n K ≤
          criticalResidueDiscrepancy n j +
            criticalResidueDiscrepancy (collatzOrbit n j) (K - j) := by
      simpa [Nat.add_sub_of_le hK_ge_j] using
        (criticalResidueDiscrepancy_add_le n j (K - j))
    have hsqrt_sub_le : Real.sqrt ((K : ℝ) - j) ≤ Real.sqrt K := by
      have hK_ge_j_real : (j : ℝ) ≤ K := by
        exact_mod_cast hK_ge_j
      exact Real.sqrt_le_sqrt (by nlinarith)
    have htail_bound :
        criticalResidueDiscrepancy (collatzOrbit n j) (K - j) ≤ Ct * Real.sqrt K := by
      have htail :
          criticalResidueDiscrepancy (collatzOrbit n j) (K - j) ≤
            Ct * Real.sqrt ((K : ℝ) - j) := by
        simpa [Nat.cast_sub hK_ge_j] using hCt (K - j) htail_index
      have hmul : Ct * Real.sqrt ((K : ℝ) - j) ≤ Ct * Real.sqrt K := by
        gcongr
      exact le_trans htail hmul
    have hj_nonneg : 0 ≤ criticalResidueDiscrepancy n j :=
      criticalResidueDiscrepancy_nonneg n j
    have hj_bound :
        criticalResidueDiscrepancy n j ≤ criticalResidueDiscrepancy n j * Real.sqrt K := by
      have : criticalResidueDiscrepancy n j * (1 : ℝ) ≤
          criticalResidueDiscrepancy n j * Real.sqrt K := by
        gcongr
      simpa using this
    have hsum_bound :
        criticalResidueDiscrepancy n j +
            criticalResidueDiscrepancy (collatzOrbit n j) (K - j) ≤
          (criticalResidueDiscrepancy n j + Ct) * Real.sqrt K := by
      calc
        criticalResidueDiscrepancy n j +
            criticalResidueDiscrepancy (collatzOrbit n j) (K - j)
            ≤ criticalResidueDiscrepancy n j * Real.sqrt K + Ct * Real.sqrt K := by
                linarith
        _ = (criticalResidueDiscrepancy n j + Ct) * Real.sqrt K := by
              ring
    have hC_ge : criticalResidueDiscrepancy n j + Ct ≤ C := by
      dsimp [C]
      linarith
    have hC_bound : (criticalResidueDiscrepancy n j + Ct) * Real.sqrt K ≤ C * Real.sqrt K := by
      gcongr
    exact le_trans hsplit (le_trans hsum_bound hC_bound)



theorem eventualCriticalResidueSqrtInput_of_eventualCriticalResidueBoundedErrorInput
    (hEventual : EventualCriticalResidueBoundedErrorInput) : EventualCriticalResidueSqrtInput := by
  intro n hn hn_odd
  obtain ⟨j, hBound⟩ := hEventual n hn hn_odd
  exact ⟨j, criticalResidueSqrtErrorAt_of_boundedErrorAt hBound⟩



theorem lowResidueSqrtErrorInput_of_criticalResidueSqrtInput
    (hCrit : CriticalResidueSqrtInput) : LowResidueSqrtErrorInput := by
  intro n hn hn_odd
  rcases hCrit n hn hn_odd with ⟨C, hC_nonneg, hC⟩
  refine ⟨⟨C, hC_nonneg, ?_⟩, ⟨C, hC_nonneg, ?_⟩, ⟨C, hC_nonneg, ?_⟩⟩
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 4 (1 : ZMod 4) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 8 (5 : ZMod 8) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 16 (5 : ZMod 16) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain


theorem lowResidueSqrtErrorAt_of_criticalResidueSqrtErrorAt
    {n : ℕ} (hCrit : CriticalResidueSqrtErrorAt n) :
    ResidueSqrtErrorAt n 4 (1 : ZMod 4) ∧
      ResidueSqrtErrorAt n 8 (5 : ZMod 8) ∧
      ResidueSqrtErrorAt n 16 (5 : ZMod 16) := by
  rcases hCrit with ⟨C, hC_nonneg, hC⟩
  refine ⟨⟨C, hC_nonneg, ?_⟩, ⟨C, hC_nonneg, ?_⟩, ⟨C, hC_nonneg, ?_⟩⟩
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 4 (1 : ZMod 4) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h16 : 0 ≤ residueDiscrepancy n K 16 (5 : ZMod 16) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 8 (5 : ZMod 8) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain
  · intro K hK
    have hsum := hC K hK
    unfold criticalResidueDiscrepancy at hsum
    have h4 : 0 ≤ residueDiscrepancy n K 4 (1 : ZMod 4) := by
      unfold residueDiscrepancy
      positivity
    have h8 : 0 ≤ residueDiscrepancy n K 8 (5 : ZMod 8) := by
      unfold residueDiscrepancy
      positivity
    have hmain : residueDiscrepancy n K 16 (5 : ZMod 16) ≤ C * Real.sqrt K := by
      linarith
    simpa [residueDiscrepancy] using hmain


theorem lowValuationDensityInput_of_criticalResidueSqrtInput
    (hCrit : CriticalResidueSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueSqrtErrorInput
    (lowResidueSqrtErrorInput_of_criticalResidueSqrtInput hCrit)




theorem valuationDensityAt_of_tail (n j k : ℕ)
    (hTail : ValuationDensityAt (collatzOrbit n j) k) :
    ValuationDensityAt n k := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hTail (ε / 2) (by positivity)
  let d : ℝ := 1 / (2 : ℝ) ^ (k - 1)
  let B : ℝ := |(orbitValCount n j k : ℝ) - (j : ℝ) * d|
  let N : ℕ := Nat.ceil (B / (ε / 2)) + 1
  refine ⟨j + max (max K₀ 1) N, ?_⟩
  intro M hM
  have hM_ge_j : j ≤ M := by omega
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM_ge_j
  have hK_ge_K₀ : K₀ ≤ K := by omega
  have hK_ge_one : 1 ≤ K := by omega
  have hK_ge_N : N ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by
    exact_mod_cast hK_ge_one
  have hTailSmall := hK₀ K hK_ge_K₀
  have hTailLinear :
      |(orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d| < (ε / 2) * K := by
    have hrew :
        |(orbitValCount (collatzOrbit n j) K k : ℝ) / K - d| =
          |(orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d| / K := by
      have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
      have hfield :
          (orbitValCount (collatzOrbit n j) K k : ℝ) / K - d =
            ((orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d) / K := by
        field_simp [hK_ne]
      rw [hfield, abs_div, abs_of_pos hK_pos]
    rw [hrew] at hTailSmall
    exact (div_lt_iff₀ hK_pos).mp hTailSmall
  have hN_lt : B / (ε / 2) < N := by
    have hle : B / (ε / 2) ≤ (Nat.ceil (B / (ε / 2)) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (B / (ε / 2)) : ℝ) < N := by
      simp [N]
    linarith
  have hB_small : B < (ε / 2) * (j + K : ℝ) := by
    have hKN : (N : ℝ) ≤ K := by
      exact_mod_cast hK_ge_N
    have hε2_pos : 0 < ε / 2 := by positivity
    have hratio : B / (ε / 2) < (j + K : ℝ) := by
      have hltK : B / (ε / 2) < K := lt_of_lt_of_le hN_lt hKN
      have hK_le : (K : ℝ) ≤ j + K := by nlinarith
      exact lt_of_lt_of_le hltK hK_le
    have := (div_lt_iff₀ hε2_pos).mp hratio
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hcount :
      (orbitValCount n (j + K) k : ℝ) =
        orbitValCount n j k + orbitValCount (collatzOrbit n j) K k := by
    exact_mod_cast orbitValCount_add n j K k
  have hnum_eq :
      (orbitValCount n (j + K) k : ℝ) - ((j + K : ℕ) : ℝ) * d =
        ((orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d) +
          ((orbitValCount n j k : ℝ) - (j : ℝ) * d) := by
    rw [hcount, Nat.cast_add]
    ring
  have hnum_bound :
      |(orbitValCount n (j + K) k : ℝ) - ((j + K : ℕ) : ℝ) * d| <
        (ε / 2) * K + B := by
    rw [hnum_eq]
    have htri :
        |((orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d) +
            ((orbitValCount n j k : ℝ) - (j : ℝ) * d)| ≤
          |(orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d| + B := by
      simpa [B, sub_eq_add_neg, abs_neg] using
        (abs_sub_le
          ((orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d)
          0
          (-((orbitValCount n j k : ℝ) - (j : ℝ) * d)))
    have hlt :
        |(orbitValCount (collatzOrbit n j) K k : ℝ) - (K : ℝ) * d| + B <
          (ε / 2) * K + B := by
      linarith
    exact lt_of_le_of_lt htri hlt
  have hden_pos : (0 : ℝ) < j + K := by nlinarith
  have hε_half_term :
      (ε / 2) * K ≤ (ε / 2) * (j + K : ℝ) := by
    have hK_le : (K : ℝ) ≤ j + K := by nlinarith
    nlinarith
  have hfinal_num :
      |(orbitValCount n (j + K) k : ℝ) - ((j + K : ℕ) : ℝ) * d| < ε * (j + K : ℝ) := by
    linarith
  have hquot_eq :
      |(orbitValCount n (j + K) k : ℝ) / ((j + K : ℕ) : ℝ) - d| =
        |(orbitValCount n (j + K) k : ℝ) - ((j + K : ℕ) : ℝ) * d| / (j + K : ℝ) := by
    have hden_ne : (j + K : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hfield :
        (orbitValCount n (j + K) k : ℝ) / ((j + K : ℕ) : ℝ) - d =
          ((orbitValCount n (j + K) k : ℝ) - ((j + K : ℕ) : ℝ) * d) / (j + K : ℝ) := by
      rw [Nat.cast_add]
      field_simp [hden_ne]
    rw [hfield, abs_div, abs_of_pos hden_pos]
  change |(orbitValCount n (j + K) k : ℝ) / ((j + K : ℕ) : ℝ) - d| < ε
  rw [hquot_eq]
  exact (div_lt_iff₀ hden_pos).2 hfinal_num



theorem tendsto_orbitResidueDensitySequence_of_residueDensity
    (n q : ℕ) [NeZero q] (r : ZMod q)
    (hRes : ResidueDensityAt n q r) :
    Tendsto (orbitResidueDensitySeq n q r)
      atTop (𝓝 (1 / (Nat.totient q : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hRes ε hε
  refine ⟨K₀, ?_⟩
  intro K hK
  simpa [orbitResidueDensitySeq] using hK₀ (K + 1) (by omega)


theorem orbitResidueDensitySeq_nonneg
    (n q : ℕ) [NeZero q] (r : ZMod q) (K : ℕ) :
    0 ≤ orbitResidueDensitySeq n q r K := by
  unfold orbitResidueDensitySeq
  positivity


theorem orbitResidueDensitySeq_le_one
    (n q : ℕ) [NeZero q] (r : ZMod q) (K : ℕ) :
    orbitResidueDensitySeq n q r K ≤ 1 := by
  unfold orbitResidueDensitySeq
  have hcount : (orbitResidueCount n (K + 1) q r : ℝ) ≤ (K + 1 : ℝ) := by
    exact_mod_cast orbitResidueCount_le n (K + 1) q r
  have hden : (0 : ℝ) < K + 1 := by positivity
  have : (orbitResidueCount n (K + 1) q r : ℝ) / (K + 1 : ℝ) ≤ 1 := by
    refine (div_le_iff₀ hden).2 ?_
    simpa using hcount
  simpa using this


theorem summable_orbitResidueDensityGenerating
    (n q : ℕ) [NeZero q] (r : ZMod q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun K : ℕ => orbitResidueDensitySeq n q r K * x ^ K) := by
  refine Summable.of_nonneg_of_le (fun K => ?_) (fun K => ?_)
    (summable_geometric_of_lt_one hx0 hx1)
  · exact mul_nonneg (orbitResidueDensitySeq_nonneg n q r K) (pow_nonneg hx0 _)
  · calc
      orbitResidueDensitySeq n q r K * x ^ K ≤ 1 * x ^ K := by
        gcongr
        exact orbitResidueDensitySeq_le_one n q r K
      _ = x ^ K := by ring



theorem sum_range_orbitResidueDensityDeltaSeq_mul_pow
    (n q : ℕ) [NeZero q] (r : ZMod q) (x : ℝ) (K : ℕ) :
    ∑ i ∈ range (K + 1), orbitResidueDensityDeltaSeq n q r i * x ^ i =
      (1 - x) * ∑ i ∈ range K, orbitResidueDensitySeq n q r i * x ^ i +
        orbitResidueDensitySeq n q r K * x ^ K := by
  induction K with
  | zero =>
      simp [orbitResidueDensityDeltaSeq, orbitResidueDensitySeq]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, orbitResidueDensityDeltaSeq, Finset.sum_range_succ]
      ring




theorem summable_norm_orbitResidueDensityAbelSeries
    (n q : ℕ) [NeZero q] (r : ZMod q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun K : ℕ => ‖orbitResidueDensityDeltaSeq n q r K * x ^ K‖) := by
  refine Summable.of_nonneg_of_le (fun K => by positivity) (fun K => ?_)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left 2)
  cases K with
  | zero =>
      rw [orbitResidueDensityDeltaSeq]
      have hle : orbitResidueDensitySeq n q r 0 ≤ 2 := by
        linarith [orbitResidueDensitySeq_le_one n q r 0]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 0), pow_zero, mul_one,
        abs_of_nonneg (orbitResidueDensitySeq_nonneg n q r 0)]
      linarith
  | succ K =>
      have hnonneg₁ : 0 ≤ orbitResidueDensitySeq n q r (K + 1) :=
        orbitResidueDensitySeq_nonneg n q r (K + 1)
      have hnonneg₀ : 0 ≤ orbitResidueDensitySeq n q r K := orbitResidueDensitySeq_nonneg n q r K
      have habs :
          |orbitResidueDensityDeltaSeq n q r (K + 1)| ≤ 2 := by
        rw [orbitResidueDensityDeltaSeq]
        have htri := abs_sub_le (orbitResidueDensitySeq n q r (K + 1)) 0
          (orbitResidueDensitySeq n q r K)
        rw [sub_zero, zero_sub, abs_neg] at htri
        have h1 : |orbitResidueDensitySeq n q r (K + 1)| = orbitResidueDensitySeq n q r (K + 1) :=
          abs_of_nonneg hnonneg₁
        have h0 : |orbitResidueDensitySeq n q r K| = orbitResidueDensitySeq n q r K :=
          abs_of_nonneg hnonneg₀
        rw [h1, h0] at htri
        linarith [orbitResidueDensitySeq_le_one n q r (K + 1),
          orbitResidueDensitySeq_le_one n q r K]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      calc
        |orbitResidueDensityDeltaSeq n q r (K + 1)| * x ^ (K + 1)
            ≤ 2 * x ^ (K + 1) := by
                gcongr



theorem orbitResidueDensityAbelMean_eq_mul_generating
    (n q : ℕ) [NeZero q] (r : ZMod q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    orbitResidueDensityAbelMean n q r x =
      (1 - x) * orbitResidueDensityGenerating n q r x := by
  have hsA := summable_orbitResidueDensityGenerating n q r hx0 hx1
  have hsD := summable_norm_orbitResidueDensityAbelSeries n q r hx0 hx1
  have hScaled :
      Tendsto (fun K : ℕ => (1 - x) * ∑ i ∈ range K, orbitResidueDensitySeq n q r i * x ^ i)
        atTop (𝓝 ((1 - x) * orbitResidueDensityGenerating n q r x)) := by
    simpa [Finset.mul_sum, mul_assoc, orbitResidueDensityGenerating] using
      ((hsA.hasSum.mul_left (1 - x)).tendsto_sum_nat)
  have hTail :
      Tendsto (fun K : ℕ => orbitResidueDensitySeq n q r K * x ^ K) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
    have hbound :
        ∀ K : ℕ, ‖orbitResidueDensitySeq n q r K * x ^ K‖ ≤ ‖x ^ K‖ := by
      intro K
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |orbitResidueDensitySeq n q r K| = orbitResidueDensitySeq n q r K := by
        exact abs_of_nonneg (orbitResidueDensitySeq_nonneg n q r K)
      rw [h1]
      calc
        orbitResidueDensitySeq n q r K * |x ^ K| ≤ 1 * |x ^ K| := by
          gcongr
          exact orbitResidueDensitySeq_le_one n q r K
        _ = |x ^ K| := by ring
    have hpowNorm : Tendsto (fun K : ℕ => ‖x ^ K‖) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 _)] using hpow
    have hnorm :
        Tendsto (fun K : ℕ => ‖orbitResidueDensitySeq n q r K * x ^ K‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun K => norm_nonneg _) hbound hpowNorm
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have hMainSucc :
      Tendsto
        (fun K : ℕ => ∑ i ∈ range (K + 1), orbitResidueDensityDeltaSeq n q r i * x ^ i)
        atTop (𝓝 ((1 - x) * orbitResidueDensityGenerating n q r x)) := by
    simpa [sum_range_orbitResidueDensityDeltaSeq_mul_pow] using hScaled.add hTail
  have hMain :
      Tendsto
        (fun K : ℕ => ∑ i ∈ range K, orbitResidueDensityDeltaSeq n q r i * x ^ i)
        atTop (𝓝 ((1 - x) * orbitResidueDensityGenerating n q r x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hMainSucc ε hε
    refine ⟨K₀ + 1, ?_⟩
    intro K hK
    have hKpos : 0 < K := by omega
    have hKm1 : K - 1 ≥ K₀ := by omega
    simpa [Nat.sub_add_cancel hKpos] using hK₀ (K - 1) hKm1
  have hHas :
      HasSum
        (fun K : ℕ => orbitResidueDensityDeltaSeq n q r K * x ^ K)
        ((1 - x) * orbitResidueDensityGenerating n q r x) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsD).2 hMain
  simpa [orbitResidueDensityAbelMean] using hHas.tsum_eq



theorem criticalResidueDensityGenerating_eq_tsum
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    criticalResidueDensityGenerating n x =
      ∑' K : ℕ, criticalResidueDensitySeq n K * x ^ K := by
  have h4 := summable_orbitResidueDensityGenerating n 4 (1 : ZMod 4) hx0 hx1
  have h8 := summable_orbitResidueDensityGenerating n 8 (5 : ZMod 8) hx0 hx1
  have h16 := summable_orbitResidueDensityGenerating n 16 (5 : ZMod 16) hx0 hx1
  have h4' :
      Summable (fun K : ℕ =>
        ((orbitResidueCount n (K + 1) 4 (1 : ZMod 4) : ℝ) / (K + 1 : ℝ)) * x ^ K) := by
    simpa [orbitResidueDensitySeq] using h4
  have h8' :
      Summable (fun K : ℕ =>
        ((orbitResidueCount n (K + 1) 8 (5 : ZMod 8) : ℝ) / (K + 1 : ℝ)) * x ^ K) := by
    simpa [orbitResidueDensitySeq] using h8
  have h16' :
      Summable (fun K : ℕ =>
        ((orbitResidueCount n (K + 1) 16 (5 : ZMod 16) : ℝ) / (K + 1 : ℝ)) * x ^ K) := by
    simpa [orbitResidueDensitySeq] using h16
  unfold criticalResidueDensityGenerating orbitResidueDensityGenerating
  rw [add_assoc, ← h8'.tsum_add h16', ← h4'.tsum_add (h8'.add h16')]
  apply tsum_congr
  intro K
  rw [criticalResidueDensitySeq_eq_sum]
  simp [orbitResidueDensitySeq]
  ring_nf



theorem summable_criticalResidueDensityGenerating
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun K : ℕ => criticalResidueDensitySeq n K * x ^ K) := by
  refine Summable.of_nonneg_of_le
    (fun K => mul_nonneg (criticalResidueDensitySeq_nonneg n K) (pow_nonneg hx0 _)) (fun K => ?_)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left 3)
  calc
    criticalResidueDensitySeq n K * x ^ K ≤ 3 * x ^ K := by
      exact mul_le_mul_of_nonneg_right (criticalResidueDensitySeq_le_three n K) (pow_nonneg hx0 _)



theorem criticalResidueDensityAbelMean_eq_mul_generating
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    criticalResidueDensityAbelMean n x =
      (1 - x) * criticalResidueDensityGenerating n x := by
  unfold criticalResidueDensityAbelMean criticalResidueDensityGenerating
  rw [orbitResidueDensityAbelMean_eq_mul_generating n 4 (1 : ZMod 4) hx0 hx1,
    orbitResidueDensityAbelMean_eq_mul_generating n 8 (5 : ZMod 8) hx0 hx1,
    orbitResidueDensityAbelMean_eq_mul_generating n 16 (5 : ZMod 16) hx0 hx1]
  ring



theorem criticalResidueDensityAbelMean_le_threeQuarters_of_forall_le
    (n : ℕ) (hcoeff : ∀ K : ℕ, criticalResidueDensitySeq n K ≤ 3 / 4)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    criticalResidueDensityAbelMean n x ≤ 3 / 4 := by
  have hsCrit := summable_criticalResidueDensityGenerating n hx0 hx1
  have hsGeom : Summable (fun K : ℕ => (3 / 4 : ℝ) * x ^ K) :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left (3 / 4 : ℝ)
  have htsum :
      ∑' K : ℕ, criticalResidueDensitySeq n K * x ^ K ≤
        ∑' K : ℕ, (3 / 4 : ℝ) * x ^ K := by
    exact hsCrit.tsum_le_tsum
      (fun K =>
        calc
          criticalResidueDensitySeq n K * x ^ K ≤ (3 / 4 : ℝ) * x ^ K := by
            gcongr
            exact hcoeff K)
      hsGeom
  have hgeom :
      ∑' K : ℕ, (3 / 4 : ℝ) * x ^ K = (3 / 4 : ℝ) * (1 - x)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  calc
    criticalResidueDensityAbelMean n x
        = (1 - x) * ∑' K : ℕ, criticalResidueDensitySeq n K * x ^ K := by
            rw [criticalResidueDensityAbelMean_eq_mul_generating n hx0 hx1,
              criticalResidueDensityGenerating_eq_tsum n hx0 hx1]
    _ ≤ (1 - x) * ∑' K : ℕ, (3 / 4 : ℝ) * x ^ K := by
          have hx_nonneg : 0 ≤ 1 - x := by linarith
          exact mul_le_mul_of_nonneg_left htsum hx_nonneg
    _ = (1 - x) * ((3 / 4 : ℝ) * (1 - x)⁻¹) := by rw [hgeom]
    _ = 3 / 4 := by
          have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx1).symm
          calc
            (1 - x) * ((3 / 4 : ℝ) * (1 - x)⁻¹)
                = (3 / 4 : ℝ) * ((1 - x) * (1 - x)⁻¹) := by ac_rfl
            _ = (3 / 4 : ℝ) * 1 := by rw [mul_inv_cancel₀ hxne]
            _ = 3 / 4 := by ring



theorem exists_large_criticalResidueDensitySeq_of_criticalResidueDensityAbelMean
    (n : ℕ)
    (hAbel : Tendsto (criticalResidueDensityAbelMean n) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ))) :
    ∃ K : ℕ, criticalResidueDensitySeq n K > 3 / 4 := by
  by_contra hNo
  have hcoeff : ∀ K : ℕ, criticalResidueDensitySeq n K ≤ 3 / 4 := by
    intro K
    by_contra hK
    exact hNo ⟨K, by linarith⟩
  have hbig : ∀ᶠ x in 𝓝[<] (1 : ℝ), 13 / 16 < criticalResidueDensityAbelMean n x := by
    exact hAbel.eventually (lt_mem_nhds (by norm_num : (13 / 16 : ℝ) < 7 / 8))
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x := by
    exact (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  obtain ⟨x, hxAll⟩ := ((hbig.and hpos).and hlt).exists
  rcases hxAll with ⟨⟨hxbig, hxpos⟩, hxlt⟩
  have hupper :=
    criticalResidueDensityAbelMean_le_threeQuarters_of_forall_le n hcoeff hxpos.le hxlt
  linarith



theorem sum_range_orbitResidueDensityDeltaSeq
    (n q : ℕ) [NeZero q] (r : ZMod q) (K : ℕ) :
    ∑ i ∈ range (K + 1), orbitResidueDensityDeltaSeq n q r i =
      orbitResidueDensitySeq n q r K := by
  induction K with
  | zero =>
      simp [orbitResidueDensityDeltaSeq, orbitResidueDensitySeq]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, orbitResidueDensityDeltaSeq]
      ring



theorem tendsto_orbitResidueDensityAbelMean_of_residueDensity
    (n q : ℕ) [NeZero q] (r : ZMod q)
    (hRes : ResidueDensityAt n q r) :
    Tendsto (orbitResidueDensityAbelMean n q r) (𝓝[<] 1)
      (𝓝 (1 / (Nat.totient q : ℝ))) := by
  unfold orbitResidueDensityAbelMean
  exact Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (by
      have hSeq := tendsto_orbitResidueDensitySequence_of_residueDensity n q r hRes
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hSeq ε hε
      refine ⟨K₀ + 1, ?_⟩
      intro K hK
      have hKpos : 0 < K := by omega
      have hK' : K - 1 ≥ K₀ := by omega
      have hMain := hK₀ (K - 1) hK'
      have hsumEq :
          ∑ i ∈ range K, orbitResidueDensityDeltaSeq n q r i =
            orbitResidueDensitySeq n q r (K - 1) := by
        simpa [Nat.sub_add_cancel hKpos] using
          (sum_range_orbitResidueDensityDeltaSeq n q r (K - 1))
      rw [hsumEq]
      exact hMain)



theorem tendsto_criticalResidueDensityAbelMean_of_lowResidueEquidistributionInput
    (hRes : LowResidueEquidistributionInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 →
      Tendsto (criticalResidueDensityAbelMean n) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ)) := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hRes n hn hn_odd
  have ht4 := tendsto_orbitResidueDensityAbelMean_of_residueDensity n 4 (1 : ZMod 4) h4
  have ht8 := tendsto_orbitResidueDensityAbelMean_of_residueDensity n 8 (5 : ZMod 8) h8
  have ht16 := tendsto_orbitResidueDensityAbelMean_of_residueDensity n 16 (5 : ZMod 16) h16
  have hsum := ht4.add (ht8.add ht16)
  have hfun :
      criticalResidueDensityAbelMean n =
        fun x ↦
          orbitResidueDensityAbelMean n 4 (1 : ZMod 4) x +
            (orbitResidueDensityAbelMean n 8 (5 : ZMod 8) x +
              orbitResidueDensityAbelMean n 16 (5 : ZMod 16) x) := by
    funext x
    simp [criticalResidueDensityAbelMean, add_assoc]
  have hsum' :
      Tendsto (criticalResidueDensityAbelMean n) (𝓝[<] 1)
        (𝓝
          (1 / (Nat.totient 4 : ℝ) +
            (1 / (Nat.totient 8 : ℝ) + 1 / (Nat.totient 16 : ℝ)))) := by
    rw [hfun]
    exact hsum
  have htot4 : Nat.totient 4 = 2 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 2) (by omega))
  have htot8 : Nat.totient 8 = 4 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 3) (by omega))
  have htot16 : Nat.totient 16 = 8 := by
    simpa using (Nat.totient_prime_pow Nat.prime_two (n := 4) (by omega))
  have hconst :
      (1 / (Nat.totient 4 : ℝ) +
        (1 / (Nat.totient 8 : ℝ) + 1 / (Nat.totient 16 : ℝ))) =
        (7 / 8 : ℝ) := by
    norm_num [htot4, htot8, htot16]
  exact hconst ▸ hsum'



theorem criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput
    (hRes : LowResidueEquidistributionInput) : CriticalResidueDensityAbelInput := by
  intro n hn hn_odd
  exact tendsto_criticalResidueDensityAbelMean_of_lowResidueEquidistributionInput hRes n hn hn_odd



theorem criticalResidueDensityAbelInput_of_criticalResidueDensityPoleInput
    (hPole : CriticalResidueDensityPoleInput) : CriticalResidueDensityAbelInput := by
  intro n hn hn_odd
  obtain ⟨E, hE, hrepr⟩ := hPole n hn hn_odd
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x := by
    exact (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  have hEventually :
      ∀ᶠ x in 𝓝[<] (1 : ℝ),
        criticalResidueDensityAbelMean n x = (7 / 8 : ℝ) + (1 - x) * E x := by
    filter_upwards [hpos, hlt] with x hxpos hxlt
    have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hxlt).symm
    calc
      criticalResidueDensityAbelMean n x
          = (1 - x) * criticalResidueDensityGenerating n x := by
              rw [criticalResidueDensityAbelMean_eq_mul_generating n hxpos.le hxlt]
      _ = (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹ + E x) := by
            rw [hrepr x hxpos hxlt]
      _ = (7 / 8 : ℝ) + (1 - x) * E x := by
            calc
              (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹ + E x)
                  = (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹) + (1 - x) * E x := by ring
              _ = (7 / 8 : ℝ) * ((1 - x) * (1 - x)⁻¹) + (1 - x) * E x := by ring
              _ = (7 / 8 : ℝ) + (1 - x) * E x := by
                    rw [mul_inv_cancel₀ hxne]
                    ring
  have hMain :
      Tendsto (fun x : ℝ => (7 / 8 : ℝ) + (1 - x) * E x) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ)) := by
    simpa using (tendsto_const_nhds.add hE)
  have hEventuallyEq :
      (fun x : ℝ => criticalResidueDensityAbelMean n x) =ᶠ[𝓝[<] 1]
        (fun x : ℝ => (7 / 8 : ℝ) + (1 - x) * E x) := hEventually
  exact hMain.congr' hEventuallyEq.symm



theorem criticalResidueDensityAbelInput_of_criticalResidueDynamicalSeriesInput
    (hDyn : CriticalResidueDynamicalSeriesInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_criticalResidueDensityPoleInput hDyn



theorem criticalResidueDensityAbelInput_of_lowResidueSqrtErrorInput
    (hErr : LowResidueSqrtErrorInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput
    (lowResidueEquidistributionInput_of_lowResidueSqrtErrorInput hErr)



theorem criticalResidueDensityAbelInput_of_lowResidueExceptionalErrorInput
    (hErr : LowResidueExceptionalErrorInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput
    (lowResidueEquidistributionInput_of_lowResidueExceptionalErrorInput hErr)



theorem criticalResidueDensityAbelInput_of_lowModulusSqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueSqrtErrorInput
    (lowResidueSqrtErrorInput_of_lowModulusSqrtBoundInput hSqrt)



theorem criticalResidueDensityAbelInput_of_criticalResidueSqrtInput
    (hCrit : CriticalResidueSqrtInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueSqrtErrorInput
    (lowResidueSqrtErrorInput_of_criticalResidueSqrtInput hCrit)



theorem lowValuationDensityInput_of_eventualLowValuationDensityInput
    (hEventual : EventualLowValuationDensityInput) : LowValuationDensityInput := by
  intro n hn hn_odd
  obtain ⟨j, h2, h3, h4⟩ := hEventual n hn hn_odd
  exact ⟨valuationDensityAt_of_tail n j 2 h2,
    valuationDensityAt_of_tail n j 3 h3,
    valuationDensityAt_of_tail n j 4 h4⟩



theorem collatz_conjecture_of_eventualLowValuationDensityInput
    (hEventual : EventualLowValuationDensityInput) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_eventualLowValuationDensityInput hEventual)



theorem lowValuationDensityInput_of_eventualCriticalResidueSqrtInput
    (hEventual : EventualCriticalResidueSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_criticalResidueSqrtInput
    (criticalResidueSqrtInput_of_eventualCriticalResidueSqrtInput hEventual)



theorem lowValuationDensityInput_of_eventualCriticalResidueBoundedErrorInput
    (hEventual : EventualCriticalResidueBoundedErrorInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_eventualCriticalResidueSqrtInput
    (eventualCriticalResidueSqrtInput_of_eventualCriticalResidueBoundedErrorInput hEventual)




theorem residueVonMangoldtDeweightingAt_of_centeredAndUnweighted
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (q : ℕ) [NeZero q] (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hRaw : OrbitCharSqrtBoundAt n q)
    (hCentered : OrbitCenteredVonMangoldtCharSqrtBoundAt n q)
    (r : ZMod q) (hr : r = -((3 : ℕ) : ZMod q)⁻¹)
    (u : (ZMod q)ˣ) (hu : (u : ZMod q) = r) :
    ResidueVonMangoldtDeweightingAt n q r := by
  have hTotalSqrt : OrbitVonMangoldtTotalSqrtErrorAt n :=
    orbitVonMangoldtTotalSqrtErrorAt_of_centeredCharSqrtBoundAt n q hcop hCentered
  have hWeightedChar : OrbitVonMangoldtCharSqrtBoundAt n q :=
    orbitVonMangoldtCharSqrtBoundAt_of_centeredAndUnweighted hCentered hRaw
  have hWeightedResidue : ResidueVonMangoldtSqrtErrorAt n q r := by
    have hWeightedResidueUnit : ResidueVonMangoldtSqrtErrorAt n q (u : ZMod q) := by
      exact residueVonMangoldtSqrtErrorAt_of_charSqrtBoundAt n q hq hcop hWeightedChar u
    simpa [hu] using hWeightedResidueUnit
  have hRawResidue : ResidueSqrtErrorAt n q r :=
    residueSqrtErrorAt_of_charSqrtBoundAt n hn hn_odd q hq h3 hcop hRaw r hr
  exact residueVonMangoldtDeweightingAt_of_sqrtError
    (residueVonMangoldtDeweightingSqrtErrorAt_of_sqrtData hq
      hWeightedResidue hRawResidue hTotalSqrt)




theorem lowModulusVonMangoldtSqrtBridgeInput_of_hybridInput
    (hSqrt : LowModulusSqrtBoundInput)
    (hCentered : LowModulusCenteredVonMangoldtSqrtInput) :
    LowModulusVonMangoldtSqrtBridgeInput := by
  intro n hn hn_odd
  obtain ⟨h4, h8, h16⟩ := hSqrt n hn hn_odd
  obtain ⟨hc4, hc8, hc16⟩ := hCentered n hn hn_odd
  have hTotalSqrt : OrbitVonMangoldtTotalSqrtErrorAt n :=
    orbitVonMangoldtTotalSqrtErrorAt_of_centeredCharSqrtBoundAt n 4
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) hc4
  refine ⟨orbitVonMangoldtTotalErrorAt_of_sqrtError hTotalSqrt, ?_, ?_, ?_⟩
  · refine ⟨orbitVonMangoldtCharSqrtBoundAt_of_centeredAndUnweighted hc4 h4, ?_⟩
    exact residueVonMangoldtDeweightingAt_of_centeredAndUnweighted n hn hn_odd
      4 (by omega) (by decide) (fun i => orbit_coprime_two_pow n hn_odd 2 i)
      h4 hc4 1 (by decide) (1 : (ZMod 4)ˣ) rfl
  · refine ⟨orbitVonMangoldtCharSqrtBoundAt_of_centeredAndUnweighted hc8 h8, ?_⟩
    exact residueVonMangoldtDeweightingAt_of_centeredAndUnweighted n hn hn_odd
      8 (by omega) (by decide) (fun i => orbit_coprime_two_pow n hn_odd 3 i)
      h8 hc8 5 (by decide) (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8))
      (by simp [ZMod.coe_unitOfCoprime])
  · refine ⟨orbitVonMangoldtCharSqrtBoundAt_of_centeredAndUnweighted hc16 h16, ?_⟩
    exact residueVonMangoldtDeweightingAt_of_centeredAndUnweighted n hn hn_odd
      16 (by omega) (by decide) (fun i => orbit_coprime_two_pow n hn_odd 4 i)
      h16 hc16 5 (by decide) (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16))
      (by simp [ZMod.coe_unitOfCoprime])



theorem lowResidueExceptionalErrorInput_of_lowModulusSqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : LowResidueExceptionalErrorInput :=
  lowResidueExceptionalErrorInput_of_lowResidueSqrtErrorInput
    (lowResidueSqrtErrorInput_of_lowModulusSqrtBoundInput hSqrt)



theorem lowValuationDensityInput_of_lowModulusSqrtBoundInput
    (hSqrt : LowModulusSqrtBoundInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowModulusSqrtBoundInput hSqrt)



theorem lowValuationDensityInput_of_hybridInput
    (hSqrt : LowModulusSqrtBoundInput)
    (hCentered : LowModulusCenteredVonMangoldtSqrtInput) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusVonMangoldtSqrtBridgeInput
    (lowModulusVonMangoldtSqrtBridgeInput_of_hybridInput hSqrt hCentered)



theorem lowResidueEquidistributionInput_of_charSum
    (hChar : CharSumCancellationInput) : LowResidueEquidistributionInput := by
  intro n hn hn_odd
  refine ⟨?_, ?_, ?_⟩
  · exact residueDensityAt_of_charSum hChar n hn hn_odd 4 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 2 i) 1 (by decide)
  · exact residueDensityAt_of_charSum hChar n hn hn_odd 8 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 3 i) 5 (by decide)
  · exact residueDensityAt_of_charSum hChar n hn hn_odd 16 (by omega) (by decide)
      (fun i => orbit_coprime_two_pow n hn_odd 4 i) 5 (by decide)



theorem criticalResidueDensityAbelInput_of_charSum
    (hChar : CharSumCancellationInput) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput
    (lowResidueEquidistributionInput_of_charSum hChar)




theorem lowValuationDensityInput_of_predictor_divisibilityConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorDivisibilityConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_divisibilityInput (hBridge hPredictor)



theorem collatz_conjecture_of_predictor_divisibilityConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorDivisibilityConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_divisibilityConsequences
      hPredictor hBridge)






def PredictorResidueConsequences : Prop :=
  PredictorContext → LowResidueEquidistributionInput






def PredictorLowModulusSqrtConsequences : Prop :=
  PredictorContext → LowModulusSqrtBoundInput



theorem lowValuationDensityInput_of_predictor_lowModulusSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusSqrtConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusSqrtBoundInput (hBridge hPredictor)




def PredictorLowResidueExceptionalConsequences : Prop :=
  PredictorContext → LowResidueExceptionalErrorInput




def PredictorLowResidueVonMangoldtConsequences : Prop :=
  PredictorContext → LowResidueVonMangoldtBridgeInput





def PredictorLowModulusVonMangoldtSqrtConsequences : Prop :=
  PredictorContext → LowModulusVonMangoldtSqrtBridgeInput





def PredictorLowModulusHybridVonMangoldtSqrtConsequences : Prop :=
  PredictorContext → (LowModulusSqrtBoundInput ∧ LowModulusCenteredVonMangoldtSqrtInput)




def PredictorLowModulusCriticalFourierSqrtConsequences : Prop :=
  PredictorContext → LowModulusCriticalFourierSqrtInput




def PredictorLowModulusCriticalHybridFourierSqrtConsequences : Prop :=
  PredictorContext → LowModulusCriticalHybridFourierSqrtInput



def PredictorLowModulusCriticalCountSqrtConsequences : Prop :=
  PredictorContext → LowModulusCriticalCountSqrtInput




def PredictorCriticalCountSqrtConsequences : Prop :=
  PredictorContext → CriticalCountSqrtInput



def PredictorCriticalResidueSqrtConsequences : Prop :=
  PredictorContext → CriticalResidueSqrtInput



def PredictorEventualLowValuationDensityConsequences : Prop :=
  PredictorContext → EventualLowValuationDensityInput




def PredictorEventualCriticalResidueSqrtConsequences : Prop :=
  PredictorContext → EventualCriticalResidueSqrtInput




def PredictorEventualCriticalResidueBoundedErrorConsequences : Prop :=
  PredictorContext → EventualCriticalResidueBoundedErrorInput





def PredictorCriticalResidueDensityAbelConsequences : Prop :=
  PredictorContext → CriticalResidueDensityAbelInput




def PredictorCriticalResidueDensityPoleConsequences : Prop :=
  PredictorContext → CriticalResidueDensityPoleInput




abbrev PredictorCriticalResidueDynamicalSeriesConsequences : Prop :=
  PredictorCriticalResidueDensityPoleConsequences



theorem lowValuationDensityInput_of_predictor_lowResidueExceptionalConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueExceptionalConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueExceptionalErrorInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_lowResidueVonMangoldtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueVonMangoldtConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowResidueVonMangoldtBridgeInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_lowModulusVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusVonMangoldtSqrtConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusVonMangoldtSqrtBridgeInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_lowModulusHybridVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusHybridVonMangoldtSqrtConsequences) :
    LowValuationDensityInput := by
  obtain ⟨hSqrt, hCentered⟩ := hBridge hPredictor
  exact lowValuationDensityInput_of_hybridInput hSqrt hCentered



theorem lowValuationDensityInput_of_predictor_lowModulusCriticalFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalFourierSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusCriticalFourierSqrtInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_lowModulusCriticalHybridFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalHybridFourierSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusCriticalHybridFourierSqrtInput
    (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_lowModulusCriticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalCountSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusCriticalCountSqrtInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_criticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalCountSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_criticalCountSqrtInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_criticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_criticalResidueSqrtInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_eventualLowValuationDensityConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualLowValuationDensityConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_eventualLowValuationDensityInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_eventualCriticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueSqrtConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_eventualCriticalResidueSqrtInput (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_eventualCriticalResidueBoundedErrorConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueBoundedErrorConsequences) :
    LowValuationDensityInput :=
  lowValuationDensityInput_of_eventualCriticalResidueBoundedErrorInput (hBridge hPredictor)



theorem not_macroscopicCriticalExceptionalSet_of_predictor_lowResidueExceptionalConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueExceptionalConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ MacroscopicCriticalExceptionalSet n :=
  not_macroscopicCriticalExceptionalSet_of_lowResidueExceptionalErrorInput (hBridge hPredictor)



theorem collatz_conjecture_of_predictor_lowResidueExceptionalConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueExceptionalConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowResidueExceptionalConsequences hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowResidueVonMangoldtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueVonMangoldtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowResidueVonMangoldtConsequences hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowModulusVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusVonMangoldtSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusVonMangoldtSqrtConsequences hPredictor hBridge)




theorem bounded_of_notDivergent (n : ℕ) (h : ¬ Divergent n) :
    ∃ M : ℕ, ∀ k : ℕ, collatzOrbit n k ≤ M := by
  unfold Divergent at h
  push Not at h
  simpa using h


theorem divergent_tail (n j : ℕ) (hDiv : Divergent n) :
    Divergent (collatzOrbit n j) := by
  by_contra hTail
  obtain ⟨Mtail, hMtail⟩ := bounded_of_notDivergent (collatzOrbit n j) hTail
  let Mprefix : ℕ := (range j).sup (fun t => collatzOrbit n t)
  have hBound : ∀ k : ℕ, collatzOrbit n k ≤ max Mprefix Mtail := by
    intro k
    by_cases hk : k < j
    · exact le_max_of_le_left (Finset.le_sup (by simp [hk]))
    · have hk_le : j ≤ k := Nat.le_of_not_gt hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk_le
      rw [collatzOrbit_add]
      exact le_max_of_le_right (hMtail t)
  obtain ⟨k, hk⟩ := hDiv (max Mprefix Mtail)
  exact not_lt_of_ge (hBound k) hk


theorem not_divergent_one : ¬ Divergent 1 := by
  intro hDiv
  obtain ⟨k, hk⟩ := hDiv 1
  rw [collatzOrbit_one] at hk
  omega





theorem orbit_descends_of_largeCriticalResidueDensitySeq
    (n K : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hLarge : criticalResidueDensitySeq n K > 3 / 4) :
    ∃ j ≤ K + 1, collatzOrbit n j < n := by
  let L := K + 1
  by_cases h_one : ∃ i ≤ L, collatzOrbit n i = 1
  · obtain ⟨i, hi_le, hi_one⟩ := h_one
    exact ⟨i, hi_le, by rw [hi_one]; omega⟩
  · push Not at h_one
    have h_ge3 : ∀ i, i < L → collatzOrbit n i ≥ 3 := by
      intro i hi
      have hodd : collatzOrbit n i % 2 = 1 := collatzOrbit_odd n hn_odd i
      have hne1 : collatzOrbit n i ≠ 1 := by
        exact h_one i (by omega)
      omega
    have hL_pos : (0 : ℝ) < L := by
      positivity
    have hcount :
        (3 / 4 : ℝ) * L < (criticalResidueCount n L : ℝ) := by
      have hLarge' : (3 / 4 : ℝ) < (criticalResidueCount n L : ℝ) / L := by
        simpa [criticalResidueDensitySeq, L] using hLarge
      exact (lt_div_iff₀ hL_pos).mp hLarge'
    have hcrit_eq :
        criticalResidueCount n L =
          orbitValCount n L 2 + orbitValCount n L 3 + orbitValCount n L 4 := by
      unfold criticalResidueCount
      rw [← orbitValCount_eq_residueCount_2 n L hn_odd,
        ← orbitValCount_eq_residueCount_3 n L hn_odd,
        ← orbitValCount_eq_residueCount_4 n L hn_odd]
    have htotal_real :
        (totalVal n L : ℝ) ≥ L + criticalResidueCount n L := by
      have h_lc := totalVal_ge_four_counts n L
      have h_c1 := orbitValCount_one_eq n L (by omega) hn_odd
      have : totalVal n L ≥ L + criticalResidueCount n L := by
        rw [hcrit_eq]
        omega
      exact_mod_cast this
    have havg : avgPadicVal n L = (totalVal n L : ℝ) / L := by
      unfold avgPadicVal
      simp [totalVal]
    have h_avg : avgPadicVal n L > 7 / 4 := by
      rw [havg]
      have htotal : (totalVal n L : ℝ) > (7 / 4 : ℝ) * L := by
        linarith
      have hdiv : (7 / 4 : ℝ) < (totalVal n L : ℝ) / L := by
        exact (lt_div_iff₀ hL_pos).2 htotal
      linarith
    have h_tv_lb : 4 * totalVal n L ≥ 7 * L + 1 :=
      totalVal_lower_from_avg n L (by omega) h_avg
    have h_dom : 3 ^ L * 2 ^ totalVal n L > 10 ^ L :=
      three_two_dominates_ten L (totalVal n L) h_tv_lb
    have h_bound : 3 ^ L * 2 ^ totalVal n L * collatzOrbit n L ≤ 10 ^ L * n :=
      orbit_H_bound n L (by omega) hn_odd h_ge3
    have h_orbit_lt : collatzOrbit n L < n := by
      by_contra h_ge
      have h_ge' : n ≤ collatzOrbit n L := by
        omega
      have h1 :
          3 ^ L * 2 ^ totalVal n L * n ≤
            3 ^ L * 2 ^ totalVal n L * collatzOrbit n L :=
        Nat.mul_le_mul_left _ h_ge'
      have h2 : 3 ^ L * 2 ^ totalVal n L * n ≤ 10 ^ L * n := by
        linarith
      have h3 : 3 ^ L * 2 ^ totalVal n L ≤ 10 ^ L :=
        Nat.le_of_mul_le_mul_right h2 (by omega)
      linarith
    exact ⟨L, by simp [L], h_orbit_lt⟩






theorem not_divergent_of_criticalResidueDensityAbelInput
    (hAbel : CriticalResidueDensityAbelInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn hn_odd hDiv
  obtain ⟨K, hK⟩ :=
    exists_large_criticalResidueDensitySeq_of_criticalResidueDensityAbelMean n
      (hAbel n hn hn_odd)
  obtain ⟨j, _, hjlt⟩ :=
    orbit_descends_of_largeCriticalResidueDensitySeq n K hn hn_odd hK
  have hTailDiv : Divergent (collatzOrbit n j) := divergent_tail n j hDiv
  by_cases hOne : collatzOrbit n j = 1
  · exact not_divergent_one (by simpa [hOne] using hTailDiv)
  · have hOdd : collatzOrbit n j % 2 = 1 := collatzOrbit_odd n hn_odd j
    have hGe3 : collatzOrbit n j ≥ 3 := by
      have hPos : collatzOrbit n j ≥ 1 := collatzOrbit_pos n (by omega) hn_odd j
      omega
    exact ih (collatzOrbit n j) hjlt hGe3 hOdd hTailDiv



theorem not_divergent_of_criticalResidueDynamicalSeriesInput
    (hDyn : CriticalResidueDynamicalSeriesInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_criticalResidueDensityAbelInput
    (criticalResidueDensityAbelInput_of_criticalResidueDynamicalSeriesInput hDyn)



theorem macroscopicCriticalExceptionalSet_of_divergent :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n → MacroscopicCriticalExceptionalSet n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn hn_odd hDiv
  by_contra hNo
  obtain ⟨K, hKlt⟩ := orbit_descends_of_not_macroscopicCriticalExceptionalSet n hn hn_odd hNo
  have hTailDiv : Divergent (collatzOrbit n K) := divergent_tail n K hDiv
  have hTailOdd : collatzOrbit n K % 2 = 1 := collatzOrbit_odd n hn_odd K
  by_cases hOne : collatzOrbit n K = 1
  · exact not_divergent_one (by simpa [hOne] using hTailDiv)
  · have hTailGe3 : collatzOrbit n K ≥ 3 := by
      have hTailPos : collatzOrbit n K ≥ 1 := collatzOrbit_pos n (by omega) hn_odd K
      omega
    have hTailMacro : MacroscopicCriticalExceptionalSet (collatzOrbit n K) :=
      ih (collatzOrbit n K) hKlt hTailGe3 hTailOdd hTailDiv
    exact hNo (macroscopicCriticalExceptionalSet_of_tail n K hTailMacro)



theorem not_divergent_of_not_macroscopicCriticalExceptionalSet
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hNo : ¬ MacroscopicCriticalExceptionalSet n) :
    ¬ Divergent n := by
  intro hDiv
  exact hNo (macroscopicCriticalExceptionalSet_of_divergent n hn hn_odd hDiv)



theorem not_divergent_of_lowResidueExceptionalErrorInput
    (hErr : LowResidueExceptionalErrorInput) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n hn hn_odd
  exact not_divergent_of_not_macroscopicCriticalExceptionalSet n hn hn_odd
    (not_macroscopicCriticalExceptionalSet_of_lowResidueExceptionalErrorInput hErr n hn hn_odd)



theorem not_divergent_of_predictor_lowResidueExceptionalConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueExceptionalConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput (hBridge hPredictor)



theorem not_divergent_of_predictor_lowResidueVonMangoldtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowResidueVonMangoldtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowResidueVonMangoldtBridgeInput (hBridge hPredictor))



theorem not_divergent_of_predictor_lowModulusVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusVonMangoldtSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowModulusVonMangoldtSqrtBridgeInput (hBridge hPredictor))



theorem not_divergent_of_predictor_lowModulusHybridVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusHybridVonMangoldtSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  obtain ⟨hSqrt, hCentered⟩ := hBridge hPredictor
  exact not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowModulusVonMangoldtSqrtBridgeInput
      (lowModulusVonMangoldtSqrtBridgeInput_of_hybridInput hSqrt hCentered))



theorem not_divergent_of_predictor_lowModulusCriticalFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalFourierSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowModulusCriticalFourierSqrtInput (hBridge hPredictor))



theorem not_divergent_of_predictor_lowModulusCriticalHybridFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalHybridFourierSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowResidueVonMangoldtBridgeInput
      (lowResidueVonMangoldtBridgeInput_of_lowModulusCriticalHybridFourierSqrtInput
        (hBridge hPredictor)))



theorem not_divergent_of_predictor_lowModulusCriticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalCountSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n hn hn_odd
  have hDensity :=
    lowValuationDensityInput_of_predictor_lowModulusCriticalCountSqrtConsequences hPredictor hBridge
  exact not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowResidueSqrtErrorInput
      (by
        intro m hm hm_odd
        obtain ⟨_, h4, h8, h16⟩ := hBridge hPredictor m hm hm_odd
        exact ⟨h4.1, h8.1, h16.1⟩))
    n hn hn_odd



theorem not_divergent_of_predictor_criticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalCountSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  let hCount :=
    lowModulusCriticalCountSqrtInput_of_criticalCountSqrtInput (hBridge hPredictor)
  exact not_divergent_of_predictor_lowModulusCriticalCountSqrtConsequences hPredictor
    (fun _ => hCount)



theorem not_divergent_of_predictor_criticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_lowResidueExceptionalErrorInput
    (lowResidueExceptionalErrorInput_of_lowResidueSqrtErrorInput
      (lowResidueSqrtErrorInput_of_criticalResidueSqrtInput (hBridge hPredictor)))



theorem not_divergent_of_predictor_eventualLowValuationDensityConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualLowValuationDensityConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n hn hn_odd hDiv
  have hColl :=
    collatz_conjecture_of_eventualLowValuationDensityInput (hBridge hPredictor)
  obtain ⟨k, hk⟩ := hColl n (by omega) hn_odd
  have hTailDiv : Divergent (collatzOrbit n k) := divergent_tail n k hDiv
  exact not_divergent_one (by simpa [hk] using hTailDiv)



theorem not_divergent_of_predictor_eventualCriticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueSqrtConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_predictor_criticalResidueSqrtConsequences hPredictor
    (fun h => criticalResidueSqrtInput_of_eventualCriticalResidueSqrtInput (hBridge h))




theorem not_divergent_of_predictor_eventualCriticalResidueBoundedErrorConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueBoundedErrorConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_predictor_eventualCriticalResidueSqrtConsequences hPredictor
    (fun h => eventualCriticalResidueSqrtInput_of_eventualCriticalResidueBoundedErrorInput
      (hBridge h))



theorem not_divergent_of_predictor_criticalResidueDensityAbelConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDensityAbelConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_criticalResidueDensityAbelInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_criticalResidueDensityPoleConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDensityPoleConsequences) :
    CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_criticalResidueDensityPoleInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_criticalResidueDynamicalSeriesConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDynamicalSeriesConsequences) :
    CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_criticalResidueDynamicalSeriesInput (hBridge hPredictor)



theorem not_divergent_of_predictor_criticalResidueDensityPoleConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDensityPoleConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_criticalResidueDensityAbelInput
    (criticalResidueDensityAbelInput_of_predictor_criticalResidueDensityPoleConsequences
      hPredictor hBridge)



theorem not_divergent_of_predictor_criticalResidueDynamicalSeriesConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDynamicalSeriesConsequences) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_criticalResidueDynamicalSeriesInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_residueConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorResidueConsequences) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_lowModulusSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusSqrtConsequences) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowModulusSqrtBoundInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_criticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueSqrtConsequences) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_criticalResidueSqrtInput (hBridge hPredictor)



theorem collatz_conjecture_of_predictor_lowModulusSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowModulusHybridVonMangoldtSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusHybridVonMangoldtSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusHybridVonMangoldtSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowModulusCriticalFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalFourierSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusCriticalFourierSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowModulusCriticalHybridFourierSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalHybridFourierSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusCriticalHybridFourierSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_lowModulusCriticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCriticalCountSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusCriticalCountSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_criticalCountSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalCountSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_criticalCountSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_criticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_criticalResidueSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_eventualLowValuationDensityConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualLowValuationDensityConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_eventualLowValuationDensityConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_eventualCriticalResidueSqrtConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueSqrtConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_eventualCriticalResidueSqrtConsequences
      hPredictor hBridge)



theorem collatz_conjecture_of_predictor_eventualCriticalResidueBoundedErrorConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueBoundedErrorConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_eventualCriticalResidueBoundedErrorConsequences
      hPredictor hBridge)




def PredictorLowModulusCharConsequences : Prop :=
  PredictorContext → LowModulusCharCancellationInput



theorem lowResidueEquidistributionInput_of_predictor_lowModulusCharConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCharConsequences) : LowResidueEquidistributionInput :=
  lowResidueEquidistributionInput_of_lowModulusCharCancellationInput (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_lowModulusCharConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCharConsequences) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_lowResidueEquidistributionInput
    (lowResidueEquidistributionInput_of_predictor_lowModulusCharConsequences hPredictor hBridge)



theorem lowValuationDensityInput_of_predictor_lowModulusCharConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCharConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_lowModulusCharCancellationInput (hBridge hPredictor)



theorem collatz_conjecture_of_predictor_lowModulusCharConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorLowModulusCharConsequences) : CollatzConjecture :=
  collatz_conjecture
    (lowValuationDensityInput_of_predictor_lowModulusCharConsequences
      hPredictor hBridge)



theorem lowValuationDensityInput_of_predictor_residueConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorResidueConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_residueEquidistributionInput (hBridge hPredictor)



theorem collatz_conjecture_of_predictor_residueConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorResidueConsequences) : CollatzConjecture :=
  collatz_conjecture (lowValuationDensityInput_of_predictor_residueConsequences hPredictor hBridge)





def PredictorCharSumConsequences : Prop :=
  PredictorContext → CharSumCancellationInput



theorem lowResidueEquidistributionInput_of_predictor_charSumConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCharSumConsequences) : LowResidueEquidistributionInput :=
  lowResidueEquidistributionInput_of_charSum (hBridge hPredictor)



theorem criticalResidueDensityAbelInput_of_predictor_charSumConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCharSumConsequences) : CriticalResidueDensityAbelInput :=
  criticalResidueDensityAbelInput_of_charSum (hBridge hPredictor)



theorem lowValuationDensityInput_of_predictor_charSumConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCharSumConsequences) : LowValuationDensityInput :=
  lowValuationDensityInput_of_residueEquidistributionInput
    (lowResidueEquidistributionInput_of_predictor_charSumConsequences hPredictor hBridge)



theorem collatz_conjecture_of_predictor_charSumConsequences
    (hPredictor : PredictorContext)
    (hBridge : PredictorCharSumConsequences) : CollatzConjecture :=
  collatz_conjecture (lowValuationDensityInput_of_predictor_charSumConsequences hPredictor hBridge)


theorem not_macroscopicCriticalExceptionalSet_of_criticalResidueBoundedErrorAt
    {n : ℕ} (hBound : CriticalResidueBoundedErrorAt n) :
    ¬ MacroscopicCriticalExceptionalSet n := by
  intro hMacro
  rcases hBound with ⟨C, hC_nonneg, hBoundK⟩
  rcases hMacro with ⟨c, hc_pos, hMacro⟩
  obtain ⟨K₀_nat, hK₀_gt⟩ := exists_nat_gt (C / c)
  have hK₀_pos : K₀_nat + 1 ≥ 1 := by omega
  obtain ⟨K, hK_ge, hK_macro⟩ := hMacro (K₀_nat + 1)
  have hK_ge1 : K ≥ 1 := le_trans hK₀_pos hK_ge
  have hBK := hBoundK K hK_ge1
  have hcK_le_C : c * (K : ℝ) ≤ C := le_trans hK_macro hBK
  have hK_gt : (K₀_nat : ℝ) + 1 ≤ K := by exact_mod_cast hK_ge
  have hcK_ge : c * ((K₀_nat : ℝ) + 1) ≤ c * (K : ℝ) := by
    exact mul_le_mul_of_nonneg_left hK_gt (le_of_lt hc_pos)
  have hcK₀_gt : c * ((K₀_nat : ℝ) + 1) > c * (C / c) := by
    apply mul_lt_mul_of_pos_left _ hc_pos
    linarith
  have hc_cancel : c * (C / c) = C := by
    field_simp [hc_pos.ne']
  linarith


theorem not_divergent_of_criticalResidueBoundedErrorAt
    {n : ℕ} (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hBound : CriticalResidueBoundedErrorAt n) :
    ¬ Divergent n :=
  not_divergent_of_not_macroscopicCriticalExceptionalSet n hn hn_odd
    (not_macroscopicCriticalExceptionalSet_of_criticalResidueBoundedErrorAt hBound)


theorem not_macroscopicCriticalExceptionalSet_of_criticalResidueSqrtErrorAt
    {n : ℕ} (hSqrt : CriticalResidueSqrtErrorAt n) :
    ¬ MacroscopicCriticalExceptionalSet n := by
  intro hMacro
  rcases lowResidueSqrtErrorAt_of_criticalResidueSqrtErrorAt hSqrt with ⟨h4s, h8s, h16s⟩
  let h4 : ResidueExceptionalErrorAt n 4 (1 : ZMod 4) :=
    residueExceptionalErrorAt_of_sqrtError h4s
  let h8 : ResidueExceptionalErrorAt n 8 (5 : ZMod 8) :=
    residueExceptionalErrorAt_of_sqrtError h8s
  let h16 : ResidueExceptionalErrorAt n 16 (5 : ZMod 16) :=
    residueExceptionalErrorAt_of_sqrtError h16s
  rcases hMacro with ⟨c, hc_pos, hMacro⟩
  have hquarter_pos : c / 4 > 0 := by linarith
  obtain ⟨K₄, hK₄⟩ :=
    eventually_residueDiscrepancy_le_of_exceptionalError h4 (c / 4) hquarter_pos
  obtain ⟨K₈, hK₈⟩ :=
    eventually_residueDiscrepancy_le_of_exceptionalError h8 (c / 4) hquarter_pos
  obtain ⟨K₁₆, hK₁₆⟩ :=
    eventually_residueDiscrepancy_le_of_exceptionalError h16 (c / 4) hquarter_pos
  let K₀ := max K₄ (max K₈ (max K₁₆ 1))
  obtain ⟨K, hK_ge, hMacroK⟩ := hMacro K₀
  have hK_ge₄ : K ≥ K₄ := le_trans (by simp [K₀]) hK_ge
  have hK_ge₈ : K ≥ K₈ := le_trans (by simp [K₀]) hK_ge
  have hK_ge₁₆ : K ≥ K₁₆ := le_trans (by simp [K₀]) hK_ge
  have hK_ge1 : K ≥ 1 := le_trans (by simp [K₀]) hK_ge
  have hsum :
      criticalResidueDiscrepancy n K ≤ (c / 4) * K + (c / 4) * K + (c / 4) * K := by
    unfold criticalResidueDiscrepancy
    gcongr
    · exact hK₄ K hK_ge₄
    · exact hK₈ K hK_ge₈
    · exact hK₁₆ K hK_ge₁₆
  have hcontr : c * (K : ℝ) ≤ (c / 4) * K + (c / 4) * K + (c / 4) * K :=
    le_trans hMacroK hsum
  have hK_pos : (0 : ℝ) < K := by
    have hK_pos_nat : 0 < K := by omega
    exact_mod_cast hK_pos_nat
  nlinarith


theorem not_divergent_of_criticalResidueSqrtErrorAt
    {n : ℕ} (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hSqrt : CriticalResidueSqrtErrorAt n) :
    ¬ Divergent n :=
  not_divergent_of_not_macroscopicCriticalExceptionalSet n hn hn_odd
    (not_macroscopicCriticalExceptionalSet_of_criticalResidueSqrtErrorAt hSqrt)


theorem not_divergent_of_eventual_criticalResidueSqrtErrorAt
    {n : ℕ} (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hSqrt : ∃ j : ℕ, CriticalResidueSqrtErrorAt (collatzOrbit n j)) :
    ¬ Divergent n := by
  intro hDiv
  rcases hSqrt with ⟨j, hSqrtJ⟩
  have hTailDiv := divergent_tail n j hDiv
  have hTailOdd := collatzOrbit_odd n hn_odd j
  by_cases hOne : collatzOrbit n j = 1
  · exact not_divergent_one (by simpa [hOne] using hTailDiv)
  · have hTailGe3 : collatzOrbit n j ≥ 3 := by
      have hPos := collatzOrbit_pos n (by omega) hn_odd j
      omega
    exact not_divergent_of_criticalResidueSqrtErrorAt hTailGe3 hTailOdd hSqrtJ hTailDiv


def EventualCriticalResidueSqrtInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    ∃ j : ℕ, CriticalResidueSqrtErrorAt (collatzOrbit n j)


theorem not_divergent_of_eventualCriticalResidueSqrtInputDiv
    (hInput : EventualCriticalResidueSqrtInputDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n hn hn_odd hDiv
  exact not_divergent_of_eventual_criticalResidueSqrtErrorAt hn hn_odd
    (hInput n hn hn_odd hDiv) hDiv


def PredictorEventualCriticalResidueSqrtConsequencesDiv : Prop :=
  PredictorContext → EventualCriticalResidueSqrtInputDiv


theorem not_divergent_of_predictor_eventualCriticalResidueSqrtConsequencesDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueSqrtConsequencesDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_eventualCriticalResidueSqrtInputDiv (hBridge hPredictor)


theorem not_divergent_of_eventual_criticalResidueBoundedErrorAt
    {n : ℕ} (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (hBound : ∃ j : ℕ, CriticalResidueBoundedErrorAt (collatzOrbit n j)) :
    ¬ Divergent n := by
  intro hDiv
  rcases hBound with ⟨j, hBoundJ⟩
  have hTailDiv := divergent_tail n j hDiv
  have hTailOdd := collatzOrbit_odd n hn_odd j
  by_cases hOne : collatzOrbit n j = 1
  · exact not_divergent_one (by simpa [hOne] using hTailDiv)
  · have hTailGe3 : collatzOrbit n j ≥ 3 := by
      have hPos := collatzOrbit_pos n (by omega) hn_odd j
      omega
    exact not_divergent_of_criticalResidueBoundedErrorAt hTailGe3 hTailOdd hBoundJ hTailDiv


def EventualCriticalResidueBoundedErrorInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    ∃ j : ℕ, CriticalResidueBoundedErrorAt (collatzOrbit n j)


theorem eventualCriticalResidueSqrtInputDiv_of_eventualCriticalResidueBoundedErrorInputDiv
    (hInput : EventualCriticalResidueBoundedErrorInputDiv) :
    EventualCriticalResidueSqrtInputDiv := by
  intro n hn hn_odd hDiv
  obtain ⟨j, hBound⟩ := hInput n hn hn_odd hDiv
  exact ⟨j, criticalResidueSqrtErrorAt_of_boundedErrorAt hBound⟩


theorem not_divergent_of_eventualCriticalResidueBoundedErrorInputDiv
    (hInput : EventualCriticalResidueBoundedErrorInputDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n hn hn_odd hDiv
  exact not_divergent_of_eventual_criticalResidueBoundedErrorAt hn hn_odd
    (hInput n hn hn_odd hDiv) hDiv


def PredictorEventualCriticalResidueBoundedErrorConsequencesDiv : Prop :=
  PredictorContext → EventualCriticalResidueBoundedErrorInputDiv


theorem not_divergent_of_predictor_eventualCriticalResidueBoundedErrorConsequencesDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorEventualCriticalResidueBoundedErrorConsequencesDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_predictor_eventualCriticalResidueSqrtConsequencesDiv hPredictor
    (fun h => eventualCriticalResidueSqrtInputDiv_of_eventualCriticalResidueBoundedErrorInputDiv
      (hBridge h))


def CriticalResidueDensityCenteredInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    Tendsto (fun x : ℝ => (1 - x) * criticalResidueDensityCenteredGenerating n x)
      (𝓝[<] 1) (𝓝 0)


def CenteredExceptionalOrbitSet (n : ℕ) : Prop :=
  n ≥ 3 ∧ n % 2 = 1 ∧ Divergent n ∧
    ¬ Tendsto (fun x : ℝ => (1 - x) * criticalResidueDensityCenteredGenerating n x)
      (𝓝[<] 1) (𝓝 0)


theorem criticalResidueDensityCenteredInputDiv_of_noCenteredExceptionalOrbitSet
    (hNoExceptional :
      ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n → ¬ CenteredExceptionalOrbitSet n) :
    CriticalResidueDensityCenteredInputDiv := by
  intro n hn hn_odd hDiv
  by_contra hFail
  exact hNoExceptional n hn hn_odd hDiv ⟨hn, hn_odd, hDiv, hFail⟩


def PredictorEliminatesCenteredExceptionalOrbitSet : Prop :=
  PredictorContext → ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n → ¬ CenteredExceptionalOrbitSet n


def CriticalResidueDensityFourierInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    Tendsto
      (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
        orbitResidueDensityFourierGenerating n 4 (1 : (ZMod 4)ˣ) x))
      (𝓝[<] 1) (𝓝 (0 : ℂ)) ∧
    Tendsto
      (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
        orbitResidueDensityFourierGenerating n 8
          (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) x))
      (𝓝[<] 1) (𝓝 (0 : ℂ)) ∧
    Tendsto
      (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
        orbitResidueDensityFourierGenerating n 16
          (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) x))
      (𝓝[<] 1) (𝓝 (0 : ℂ))


def ExceptionalOrbitSet (n : ℕ) : Prop :=
  n ≥ 3 ∧ n % 2 = 1 ∧ Divergent n ∧
    ¬ (Tendsto
          (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
            orbitResidueDensityFourierGenerating n 4 (1 : (ZMod 4)ˣ) x))
          (𝓝[<] 1) (𝓝 (0 : ℂ)) ∧
        Tendsto
          (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
            orbitResidueDensityFourierGenerating n 8
              (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)) x))
          (𝓝[<] 1) (𝓝 (0 : ℂ)) ∧
        Tendsto
          (fun x : ℝ => (((1 - x : ℝ) : ℂ) *
            orbitResidueDensityFourierGenerating n 16
              (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 16)) x))
          (𝓝[<] 1) (𝓝 (0 : ℂ)))


theorem criticalResidueDensityFourierInputDiv_of_noExceptionalOrbitSet
    (hNoExceptional :
      ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n → ¬ ExceptionalOrbitSet n) :
    CriticalResidueDensityFourierInputDiv := by
  intro n hn hn_odd hDiv
  by_contra hFail
  exact hNoExceptional n hn hn_odd hDiv ⟨hn, hn_odd, hDiv, hFail⟩


def PredictorEliminatesExceptionalOrbitSet : Prop :=
  PredictorContext → ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n → ¬ ExceptionalOrbitSet n


def PredictorCriticalResidueFourierConsequencesDiv : Prop :=
  PredictorContext → CriticalResidueDensityFourierInputDiv


theorem predictorCriticalResidueFourierConsequencesDiv_of_predictorEliminatesExceptionalOrbitSet
    (hBridge : PredictorEliminatesExceptionalOrbitSet) :
    PredictorCriticalResidueFourierConsequencesDiv := by
  intro hPredictor
  exact criticalResidueDensityFourierInputDiv_of_noExceptionalOrbitSet (hBridge hPredictor)


def CriticalResidueDensityPoleInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    ∃ E : ℝ → ℝ,
      Tendsto (fun x : ℝ => (1 - x) * E x) (𝓝[<] 1) (𝓝 0) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        criticalResidueDensityGenerating n x =
          (7 / 8 : ℝ) * (1 - x)⁻¹ + E x


theorem criticalResidueDensityGenerating_eq_principalPart_add_centered
    (n : ℕ) (x : ℝ) :
    criticalResidueDensityGenerating n x =
      criticalResidueDensityPrincipalPart x + criticalResidueDensityCenteredGenerating n x := by
  unfold criticalResidueDensityCenteredGenerating
    criticalResidueDensityPrincipalPart
  ring


theorem criticalResidueDensityPoleInputDiv_of_centeredInputDiv
    (hCentered : CriticalResidueDensityCenteredInputDiv) :
    CriticalResidueDensityPoleInputDiv := by
  intro n hn hn_odd hDiv
  refine ⟨criticalResidueDensityCenteredGenerating n, hCentered n hn hn_odd hDiv, ?_⟩
  intro x hx0 hxlt
  exact criticalResidueDensityGenerating_eq_principalPart_add_centered n x


def CriticalResidueDensityAbelInputDiv : Prop :=
  ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → Divergent n →
    Tendsto (criticalResidueDensityAbelMean n) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ))


theorem not_divergent_of_criticalResidueDensityAbelInputDiv
    (hAbel : CriticalResidueDensityAbelInputDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn hn_odd hDiv
  have hAbelN := hAbel n hn hn_odd hDiv
  obtain ⟨K, hK⟩ :=
    exists_large_criticalResidueDensitySeq_of_criticalResidueDensityAbelMean n hAbelN
  obtain ⟨j, _, hjlt⟩ :=
    orbit_descends_of_largeCriticalResidueDensitySeq n K hn hn_odd hK
  have hTailDiv : Divergent (collatzOrbit n j) := divergent_tail n j hDiv
  by_cases hOne : collatzOrbit n j = 1
  · exact not_divergent_one (by simpa [hOne] using hTailDiv)
  · have hOdd : collatzOrbit n j % 2 = 1 := collatzOrbit_odd n hn_odd j
    have hGe3 : collatzOrbit n j ≥ 3 := by
      have hPos : collatzOrbit n j ≥ 1 := collatzOrbit_pos n (by omega) hn_odd j
      omega
    exact ih (collatzOrbit n j) hjlt hGe3 hOdd hTailDiv


theorem criticalResidueDensityAbelInputDiv_of_poleInputDiv
    (hPole : CriticalResidueDensityPoleInputDiv) : CriticalResidueDensityAbelInputDiv := by
  intro n hn hn_odd hDiv
  obtain ⟨E, hE, hrepr⟩ := hPole n hn hn_odd hDiv
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x := by
    exact (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  have hEventually :
      ∀ᶠ x in 𝓝[<] (1 : ℝ),
        criticalResidueDensityAbelMean n x = (7 / 8 : ℝ) + (1 - x) * E x := by
    filter_upwards [hpos, hlt] with x hxpos hxlt
    have hxne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt hxlt).symm
    calc
      criticalResidueDensityAbelMean n x
          = (1 - x) * criticalResidueDensityGenerating n x := by
              rw [criticalResidueDensityAbelMean_eq_mul_generating n hxpos.le hxlt]
      _ = (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹ + E x) := by
            rw [hrepr x hxpos hxlt]
      _ = (7 / 8 : ℝ) + (1 - x) * E x := by
            calc
              (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹ + E x)
                  = (1 - x) * ((7 / 8 : ℝ) * (1 - x)⁻¹) + (1 - x) * E x := by ring
              _ = (7 / 8 : ℝ) * ((1 - x) * (1 - x)⁻¹) + (1 - x) * E x := by ring
              _ = (7 / 8 : ℝ) + (1 - x) * E x := by
                    rw [mul_inv_cancel₀ hxne]
                    ring
  have hMain :
      Tendsto (fun x : ℝ => (7 / 8 : ℝ) + (1 - x) * E x) (𝓝[<] 1) (𝓝 (7 / 8 : ℝ)) := by
    simpa using (tendsto_const_nhds.add hE)
  have hEventuallyEq :
      (fun x : ℝ => criticalResidueDensityAbelMean n x) =ᶠ[𝓝[<] 1]
        (fun x : ℝ => (7 / 8 : ℝ) + (1 - x) * E x) := hEventually
  exact hMain.congr' hEventuallyEq.symm


def PredictorCriticalResidueDensityPoleConsequencesDiv : Prop :=
  PredictorContext → CriticalResidueDensityPoleInputDiv


def PredictorCriticalResidueCenteredConsequencesDiv : Prop :=
  PredictorContext → CriticalResidueDensityCenteredInputDiv


theorem predictorCriticalResidueCenteredConsequencesDiv_of_predictorEliminatesCenteredExceptionalOrbitSet
    (hBridge : PredictorEliminatesCenteredExceptionalOrbitSet) :
    PredictorCriticalResidueCenteredConsequencesDiv := by
  intro hPredictor
  exact criticalResidueDensityCenteredInputDiv_of_noCenteredExceptionalOrbitSet (hBridge hPredictor)


theorem criticalResidueDensityPoleInputDiv_of_predictor_centeredConsequencesDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueCenteredConsequencesDiv) :
    CriticalResidueDensityPoleInputDiv :=
  criticalResidueDensityPoleInputDiv_of_centeredInputDiv (hBridge hPredictor)


theorem not_divergent_of_predictor_criticalResidueDensityPoleConsequencesDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueDensityPoleConsequencesDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n := by
  have hAbel : CriticalResidueDensityAbelInputDiv :=
    criticalResidueDensityAbelInputDiv_of_poleInputDiv (hBridge hPredictor)
  exact not_divergent_of_criticalResidueDensityAbelInputDiv hAbel


theorem not_divergent_of_predictor_centeredConsequencesDiv
    (hPredictor : PredictorContext)
    (hBridge : PredictorCriticalResidueCenteredConsequencesDiv) :
    ∀ n : ℕ, n ≥ 3 → n % 2 = 1 → ¬ Divergent n :=
  not_divergent_of_predictor_criticalResidueDensityPoleConsequencesDiv hPredictor
    (fun h => criticalResidueDensityPoleInputDiv_of_centeredInputDiv (hBridge h))

end AssumedCollatz
