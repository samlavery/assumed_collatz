













import AssumedCollatz.Axioms
import AssumedCollatz.Collatz
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AssumedCollatz

open Finset






def OrbitCharCancellationAt (n q : ℕ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ‖∑ i ∈ Finset.range K, χ ((collatzOrbit n i : ℕ) : ZMod q)‖ / (K : ℝ) < ε




def OrbitCharSqrtBoundAt (n q : ℕ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
      ‖∑ i ∈ Finset.range K, χ ((collatzOrbit n i : ℕ) : ZMod q)‖ ≤ C * Real.sqrt K



theorem orbitCharCancellationAt_of_sqrtBound
    {n q : ℕ} (hSqrt : OrbitCharSqrtBoundAt n q) : OrbitCharCancellationAt n q := by
  intro χ hχ ε hε
  obtain ⟨C, hC_nonneg, hCbound⟩ := hSqrt χ hχ
  let N : ℕ := Nat.ceil (C / ε) + 1
  refine ⟨N ^ 2, fun K hK => ?_⟩
  have hN_pos_nat : 0 < N := by
    simp [N]
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (pow_pos hN_pos_nat 2) hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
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
  have hmain : ‖∑ i ∈ Finset.range K, χ ((collatzOrbit n i : ℕ) : ZMod q)‖ < ε * K := by
    calc
      ‖∑ i ∈ Finset.range K, χ ((collatzOrbit n i : ℕ) : ZMod q)‖
          ≤ C * Real.sqrt K := hbound
      _ < (ε * Real.sqrt K) * Real.sqrt K := by
          gcongr
      _ = ε * K := by
          rw [mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ K by positivity)]
  exact (div_lt_iff₀ hK_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)



private theorem units_inv_mul_eq_one_iff {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) (x : ZMod q) :
    (↑(u⁻¹) : ZMod q) * x = 1 ↔ x = (↑u : ZMod q) := by
  constructor
  · intro h
    have h1 : (↑u : ZMod q) * ((↑(u⁻¹) : ZMod q) * x) = (↑u : ZMod q) := by rw [h, mul_one]
    simp only [← mul_assoc] at h1
    have h2 : (↑u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := by exact_mod_cast u.mul_inv
    rw [h2, one_mul] at h1; exact h1
  · intro h
    rw [h]; exact_mod_cast u.inv_mul




theorem dvd_3m_add_1_iff (q : ℕ) (h3 : Nat.Coprime 3 q) (m : ℕ) :
    q ∣ (3 * m + 1) ↔ ((m : ℕ) : ZMod q) = -((3 : ℕ) : ZMod q)⁻¹ := by
  have h3u : IsUnit ((3 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 3 q).mpr h3
  have h3inv : ((3 : ℕ) : ZMod q)⁻¹ * ((3 : ℕ) : ZMod q) = 1 :=
    ZMod.inv_mul_of_unit _ h3u
  have h3mul : ((3 : ℕ) : ZMod q) * ((3 : ℕ) : ZMod q)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ h3u
  constructor
  · intro h
    have h0 : ((3 * m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have h1 : ((3 : ℕ) : ZMod q) * ((m : ℕ) : ZMod q) + 1 = 0 := by push_cast at h0; exact h0
    have h2 : ((3 : ℕ) : ZMod q) * ((m : ℕ) : ZMod q) = -1 := eq_neg_of_add_eq_zero_left h1
    calc ((m : ℕ) : ZMod q)
        = ((3 : ℕ) : ZMod q)⁻¹ * (((3 : ℕ) : ZMod q) * ((m : ℕ) : ZMod q)) := by
          rw [← mul_assoc, h3inv, one_mul]
      _ = ((3 : ℕ) : ZMod q)⁻¹ * (-1) := by rw [h2]
      _ = -((3 : ℕ) : ZMod q)⁻¹ := by ring
  · intro h
    apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast
    calc ((3 : ℕ) : ZMod q) * ((m : ℕ) : ZMod q) + 1
        = ((3 : ℕ) : ZMod q) * (-((3 : ℕ) : ZMod q)⁻¹) + 1 := by rw [h]
      _ = -(((3 : ℕ) : ZMod q) * ((3 : ℕ) : ZMod q)⁻¹) + 1 := by ring
      _ = -1 + 1 := by rw [h3mul]
      _ = 0 := by ring


theorem orbitDivCount_eq_filter (n K q : ℕ) (h3 : Nat.Coprime 3 q) :
    orbitDivCount n K q =
      ((range K).filter (fun i =>
        ((collatzOrbit n i : ℕ) : ZMod q) = -((3 : ℕ) : ZMod q)⁻¹)).card := by
  simp only [orbitDivCount]
  rw [← Finset.card_filter]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => dvd_3m_add_1_iff q h3 (collatzOrbit n i))



private theorem char_norm_unit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) : ‖χ (↑u : ZMod q)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one])
    (Fintype.card_pos.ne')

private theorem char_orthog {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) (x : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q) * x) =
      if x = (↑u : ZMod q) then (Nat.totient q : ℂ) else 0 := by
  rw [DirichletCharacter.sum_characters_eq]
  simp only [units_inv_mul_eq_one_iff]




private theorem count_char_identity {q : ℕ} [NeZero q]
    (f : ℕ → ZMod q) (K : ℕ) (u : (ZMod q)ˣ) :
    (Nat.totient q : ℂ) *
      (((range K).filter (fun i => f i = ↑u)).card : ℂ) =
    ∑ χ : DirichletCharacter ℂ q,
      χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i) := by
  
  conv_lhs => rw [← Finset.sum_boole, Finset.mul_sum]
  
  conv_rhs =>
    arg 2; ext χ; rw [Finset.mul_sum]; arg 2; ext i
    rw [← map_mul]
  rw [Finset.sum_comm]
  
  congr 1; ext i
  rw [char_orthog]
  split_ifs <;> simp [*]

open Classical in
theorem orbit_div_sqrtError_of_charSqrtBoundAt
    (n : ℕ) (_hn : n ≥ 3) (_hn_odd : n % 2 = 1)
    (q : ℕ) (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hSqrtAt : OrbitCharSqrtBoundAt n q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K ≥ 1,
      |(orbitDivCount n K q : ℝ) - (K : ℝ) / (Nat.totient q : ℝ)| ≤ C * Real.sqrt K := by
  haveI : NeZero q := ⟨by omega⟩
  have hφ_pos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  have h3u : IsUnit ((3 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 3 q).mpr h3
  have h_inv_unit : IsUnit (((3 : ℕ) : ZMod q)⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h3u)
  have h_target_unit : IsUnit (-((3 : ℕ) : ZMod q)⁻¹) := h_inv_unit.neg
  let u := h_target_unit.unit
  have hu : (↑u : ZMod q) = -((3 : ℕ) : ZMod q)⁻¹ := h_target_unit.unit_spec
  let f : ℕ → ZMod q := fun i => ((collatzOrbit n i : ℕ) : ZMod q)
  have hf_unit : ∀ i, IsUnit (f i) :=
    fun i => (ZMod.isUnit_iff_coprime _ q).mpr (hcop i)
  have h_char_bounds : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K ≥ 1, χ ≠ 1 → ‖∑ i ∈ range K, χ (f i)‖ ≤ C * Real.sqrt K := by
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
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have h_count_eq : (orbitDivCount n K q : ℝ) =
      (((range K).filter (fun i => f i = ↑u)).card : ℝ) := by
    congr 1
    rw [orbitDivCount_eq_filter n K q h3]
    exact congrArg Finset.card (Finset.filter_congr (fun i _ => by
      rw [show f i = ((collatzOrbit n i : ℕ) : ZMod q) from rfl, hu]))
  rw [h_count_eq]
  set Ccount := ((range K).filter (fun i => f i = ↑u)).card with hCcount_def
  have h_id := count_char_identity f K u
  let g : DirichletCharacter ℂ q → ℂ :=
    fun χ => χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i)
  have h_principal_sum : ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (K : ℂ) := by
    have hone : ∀ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (1 : ℂ) :=
      fun i _ => MulChar.one_apply (hf_unit i)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h_principal_u : (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) = 1 :=
    MulChar.one_apply (Units.isUnit u⁻¹)
  have h_principal_term : g 1 = (K : ℂ) := by
    change (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) *
      ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = ↑K
    rw [h_principal_u, one_mul, h_principal_sum]
  have h_split : ∑ χ : DirichletCharacter ℂ q, g χ =
      g 1 + ∑ χ ∈ S, g χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h_diff : (↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) - (↑K : ℂ) = ∑ χ ∈ S, g χ := by
    have h1 : (↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) = ∑ χ : DirichletCharacter ℂ q, g χ := h_id
    rw [h1, h_split, h_principal_term, add_sub_cancel_left]
  have h_norm_le : ‖(↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) - (↑K : ℂ)‖ ≤
      ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ := by
    rw [h_diff]
    calc ‖∑ χ ∈ S, g χ‖
        ≤ ∑ χ ∈ S, ‖g χ‖ := norm_sum_le _ _
      _ = ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q)‖ * ‖∑ i ∈ range K, χ (f i)‖ := by
          congr 1
          ext χ
          exact norm_mul _ _
      _ = ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ := by
          congr 1
          ext χ
          rw [char_norm_unit χ u⁻¹, one_mul]
  have h_each_le : ∀ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ ≤ C_of χ * Real.sqrt K := by
    intro χ hχ
    exact hCbound_of χ K hK (Finset.ne_of_mem_erase hχ)
  have h_sum_le : ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ ≤ B * Real.sqrt K := by
    calc
      ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖
          ≤ ∑ χ ∈ S, C_of χ * Real.sqrt K := Finset.sum_le_sum fun χ hχ => h_each_le χ hχ
      _ = B * Real.sqrt K := by
          simp [B, Finset.sum_mul]
  have h_norm_bound : ‖(↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) - (↑K : ℂ)‖ ≤
      B * Real.sqrt K :=
    le_trans h_norm_le h_sum_le
  have h_norm_eq : ‖(↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) - (↑K : ℂ)‖ =
      |(↑(Nat.totient q) : ℝ) * (↑Ccount : ℝ) - (↑K : ℝ)| := by
    have : (↑(Nat.totient q) : ℂ) * (↑Ccount : ℂ) - (↑K : ℂ) =
        ((↑(Nat.totient q) * ↑Ccount - ↑K : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have h_real_bound : |(↑(Nat.totient q) : ℝ) * (↑Ccount : ℝ) - (↑K : ℝ)| ≤
      B * Real.sqrt K := by
    rw [← h_norm_eq]
    exact h_norm_bound
  have h_scaled : (↑(Nat.totient q) : ℝ) * |(↑Ccount : ℝ) - (↑K : ℝ) / (Nat.totient q : ℝ)| ≤
      B * Real.sqrt K := by
    have h_factor :
        (↑(Nat.totient q) : ℝ) * ((↑Ccount : ℝ) - (↑K : ℝ) / (Nat.totient q : ℝ)) =
          (↑(Nat.totient q) : ℝ) * (↑Ccount : ℝ) - (↑K : ℝ) := by
      field_simp [hφ_ne]
    have : |(↑(Nat.totient q) : ℝ) * ((↑Ccount : ℝ) - (↑K : ℝ) / (Nat.totient q : ℝ))| ≤
        B * Real.sqrt K := by
      simpa [h_factor] using h_real_bound
    simpa [abs_mul, abs_of_pos hφ_pos] using this
  have h_final :
      |(↑Ccount : ℝ) - (↑K : ℝ) / (Nat.totient q : ℝ)| ≤
        ((B * Real.sqrt K) / (Nat.totient q : ℝ)) := by
    exact (le_div_iff₀ hφ_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h_scaled)
  have h_rhs :
      (B * Real.sqrt K) / (Nat.totient q : ℝ) =
        (B / (Nat.totient q : ℝ)) * Real.sqrt K := by
    field_simp [hφ_ne]
  simpa [h_rhs] using h_final

open Classical in
theorem orbit_div_equidist_of_charCancellationAt
    (n : ℕ) (_hn : n ≥ 3) (_hn_odd : n % 2 = 1)
    (q : ℕ) (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q)
    (hCharAt : OrbitCharCancellationAt n q) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      |(orbitDivCount n K q : ℝ) / K - 1 / (Nat.totient q : ℝ)| < ε := by
  haveI : NeZero q := ⟨by omega⟩
  intro ε hε
  have hφ_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt hφ_pos
  
  have h3u : IsUnit ((3 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime 3 q).mpr h3
  have h_inv_unit : IsUnit (((3 : ℕ) : ZMod q)⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h3u)
  have h_target_unit : IsUnit (-((3 : ℕ) : ZMod q)⁻¹) := h_inv_unit.neg
  let u := h_target_unit.unit
  have hu : (↑u : ZMod q) = -((3 : ℕ) : ZMod q)⁻¹ := h_target_unit.unit_spec
  
  let f : ℕ → ZMod q := fun i => ((collatzOrbit n i : ℕ) : ZMod q)
  have hf_unit : ∀ i, IsUnit (f i) :=
    fun i => (ZMod.isUnit_iff_coprime _ q).mpr (hcop i)
  
  let N := Fintype.card (DirichletCharacter ℂ q)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let ε' := ε * (Nat.totient q : ℝ) / ((N : ℝ) + 1)
  have hε'_pos : ε' > 0 := div_pos (mul_pos hε hφ_pos) (by linarith)
  
  have h_char_bounds : ∀ χ : DirichletCharacter ℂ q, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      χ ≠ 1 → ‖∑ i ∈ range K, χ (f i)‖ / (K : ℝ) < ε' := by
    intro χ; by_cases hχ : χ = 1
    · exact ⟨0, fun _ _ h => absurd hχ h⟩
    · obtain ⟨K₀, hK₀⟩ := hCharAt χ hχ ε' hε'_pos
      exact ⟨K₀, fun K hK _ => hK₀ K hK⟩
  choose K₀_of hK₀_of using h_char_bounds
  refine ⟨max ((Finset.univ : Finset (DirichletCharacter ℂ q)).sup K₀_of) 1, fun K hK => ?_⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  
  have hK_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ i ∈ range K, χ (f i)‖ / (K : ℝ) < ε' := by
    intro χ hχ
    exact hK₀_of χ K
      (le_trans (Finset.le_sup (f := K₀_of) (Finset.mem_univ χ)) (by omega)) hχ
  
  have h_count_eq : (orbitDivCount n K q : ℝ) =
      (((range K).filter (fun i => f i = ↑u)).card : ℝ) := by
    congr 1; rw [orbitDivCount_eq_filter n K q h3]
    exact congrArg Finset.card (Finset.filter_congr (fun i _ => by
      rw [show f i = ((collatzOrbit n i : ℕ) : ZMod q) from rfl, hu]))
  rw [h_count_eq]
  set C := ((range K).filter (fun i => f i = ↑u)).card with hC_def
  
  have h_id := count_char_identity f K u
  
  let g : DirichletCharacter ℂ q → ℂ :=
    fun χ => χ (↑(u⁻¹) : ZMod q) * ∑ i ∈ range K, χ (f i)
  have h_principal_sum : ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (K : ℂ) := by
    have hone : ∀ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = (1 : ℂ) :=
      fun i _ => MulChar.one_apply (hf_unit i)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h_principal_u : (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) = 1 :=
    MulChar.one_apply (Units.isUnit u⁻¹)
  have h_principal_term : g 1 = (K : ℂ) := by
    change (1 : DirichletCharacter ℂ q) (↑(u⁻¹) : ZMod q) *
      ∑ i ∈ range K, (1 : DirichletCharacter ℂ q) (f i) = ↑K
    rw [h_principal_u, one_mul, h_principal_sum]
  
  let S := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  
  have h_split : ∑ χ : DirichletCharacter ℂ q, g χ =
      g 1 + ∑ χ ∈ S, g χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  
  have h_diff : (↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ) = ∑ χ ∈ S, g χ := by
    have h1 : (↑(Nat.totient q) : ℂ) * (↑C : ℂ) = ∑ χ : DirichletCharacter ℂ q, g χ := h_id
    rw [h1, h_split, h_principal_term, add_sub_cancel_left]
  
  have h_norm_le : ‖(↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ)‖ ≤
      ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ := by
    rw [h_diff]
    calc ‖∑ χ ∈ S, g χ‖
        ≤ ∑ χ ∈ S, ‖g χ‖ := norm_sum_le _ _
      _ = ∑ χ ∈ S, ‖χ (↑(u⁻¹) : ZMod q)‖ * ‖∑ i ∈ range K, χ (f i)‖ := by
          congr 1; ext (χ : DirichletCharacter ℂ q); exact norm_mul _ _
      _ = ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ := by
          congr 1; ext (χ : DirichletCharacter ℂ q); rw [char_norm_unit χ u⁻¹, one_mul]
  
  have h_each_le : ∀ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ ≤ ε' * K := by
    intro χ hχ
    exact le_of_lt ((div_lt_iff₀ hK_pos).mp (hK_bound χ (Finset.ne_of_mem_erase hχ)))
  
  have h_sum_le : ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ ≤ S.card * (ε' * K) := by
    have := Finset.sum_le_card_nsmul _ _ (ε' * K) h_each_le
    rwa [nsmul_eq_mul] at this
  have h_card_lt : (S.card : ℝ) < (N : ℝ) := by
    exact_mod_cast Finset.card_erase_lt_of_mem
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
  have h_lt_N : S.card * (ε' * K) < N * (ε' * K) :=
    mul_lt_mul_of_pos_right h_card_lt (mul_pos hε'_pos hK_pos)
  have h_N_bound : (N : ℝ) * (ε' * K) < ε * (Nat.totient q : ℝ) * K := by
    have : (N : ℝ) * (ε' * K) = ε * (Nat.totient q : ℝ) * K * ((N : ℝ) / ((N : ℝ) + 1)) := by
      simp only [ε']; ring
    rw [this]
    exact mul_lt_of_lt_one_right (mul_pos (mul_pos hε hφ_pos) hK_pos)
      (Bound.div_lt_one_of_pos_of_lt (by linarith) (by linarith))
  
  have h_norm_bound : ‖(↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ)‖ <
      ε * (Nat.totient q : ℝ) * K :=
    calc ‖(↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ)‖
        ≤ ∑ χ ∈ S, ‖∑ i ∈ range K, χ (f i)‖ := h_norm_le
      _ ≤ S.card * (ε' * K) := h_sum_le
      _ < N * (ε' * K) := h_lt_N
      _ < ε * (Nat.totient q : ℝ) * K := h_N_bound
  
  have h_norm_eq : ‖(↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ)‖ =
      |(↑(Nat.totient q) : ℝ) * (↑C : ℝ) - (↑K : ℝ)| := by
    have : (↑(Nat.totient q) : ℂ) * (↑C : ℂ) - (↑K : ℂ) =
        ((↑(Nat.totient q) * ↑C - ↑K : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  
  have h_real_bound : |(↑(Nat.totient q) : ℝ) * (↑C : ℝ) - (↑K : ℝ)| <
      ε * (Nat.totient q : ℝ) * K := by
    rw [← h_norm_eq]; exact h_norm_bound
  
  rw [div_sub_div _ _ hK_ne hφ_ne, abs_div, abs_of_pos (mul_pos hK_pos hφ_pos),
      div_lt_iff₀ (mul_pos hK_pos hφ_pos)]
  calc |↑C * ↑(Nat.totient q) - ↑K * 1|
      = |↑(Nat.totient q) * ↑C - ↑K| := by congr 1; ring
    _ < ε * ↑(Nat.totient q) * ↑K := h_real_bound
    _ = ε * (↑K * ↑(Nat.totient q)) := by ring



theorem grh_orbit_div_equidist (hChar : CharSumCancellationInput)
    (n : ℕ) (hn : n ≥ 3) (hn_odd : n % 2 = 1)
    (q : ℕ) (hq : q ≥ 2) (h3 : Nat.Coprime 3 q)
    (hcop : ∀ i, Nat.Coprime (collatzOrbit n i) q) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      |(orbitDivCount n K q : ℝ) / K - 1 / (Nat.totient q : ℝ)| < ε :=
  orbit_div_equidist_of_charCancellationAt n hn hn_odd q hq h3 hcop
    (fun χ hχ ε hε => hChar n hn hn_odd q hq χ hχ ε hε)

end AssumedCollatz
