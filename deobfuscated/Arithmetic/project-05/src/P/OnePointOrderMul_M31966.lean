module
public import P.FinitePlaceOrder_M44073
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries_1

open IsDedekindDomain NumberField

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_of_order_eq {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-finite_place_order v x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma div_at_iff_le_order {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt_1 v x n ↔ (n : ℤ) ≤ finite_place_order v x := by
  rw [DivAt_1, valuation_eq_exp_neg_of_order_eq v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma one_point_order_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_3 (x : F) (k : ℕ) : finite_place_order v (x ^ k) = k * finite_place_order v x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma finite_place_order_inv_1 (x : F) : finite_place_order v x⁻¹ = -finite_place_order v x := by
  simp only [finite_place_order, map_inv₀, WithZero.log_inv]

private lemma reduced_evaluation_eq_one_iff {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ finite_place_order v x = 0 := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma div_at_of_order_le {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ finite_place_order v x) : DivAt_1 v x n := by
  by_cases hx : x = 0
  · simp [DivAt_1, hx]
  · exact (div_at_iff_le_order v hx n).2 (h hx)

private lemma finite_place_order_nonneg_of_div_at {x : F} (hx : x ≠ 0) (h : DivAt_1 v x 0) : 0 ≤ finite_place_order v x := by
  simpa using (div_at_iff_le_order v hx 0).1 h

private lemma finite_place_order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ finite_place_order v (k : F) := by
  refine finite_place_order_nonneg_of_div_at v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt_1] using h

private lemma div_at_zero_iff_integral (x : F) : DivAt_1 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt_1, Valuation.mem_integer_iff]

private lemma integral_weierstrass_invariants {W : WeierstrassCurve F} (h : IntegralAt_1 v W) :
    DivAt_1 v W.c₄ 0 ∧ DivAt_1 v W.c₆ 0 ∧ DivAt_1 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [div_at_zero_iff_integral] at h₁ h₂ h₃ h₄ h₆
  rw [div_at_zero_iff_integral, div_at_zero_iff_integral, div_at_zero_iff_integral]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma order_of_1728_eq_zero :
    0 ≤ finite_place_order v (1728 : F) ∧ finite_place_order v (1728 : F) ≤ 6 * finite_place_order v (6 : F) := by
  have h_loc_8971 := finite_place_order_nat_cast_nonneg v 27 (by norm_num)
  have h1728 := finite_place_order_nat_cast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (finite_place_order v) h
  rw [one_point_order_mul v (by norm_num) (by norm_num), finite_place_order_pow_3] at h'
  push_cast at h_loc_8971 h1728 h'
  constructor <;> omega

private lemma exists_local_uniform_crt (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_loc_6046 : finite_place_order v π = 1 := by simp [finite_place_order, hπ]
  set N : ℕ := (finite_place_order v W.a₁).natAbs + (finite_place_order v W.a₂).natAbs + (finite_place_order v W.a₃).natAbs +
    (finite_place_order v W.a₄).natAbs + (finite_place_order v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ finite_place_order v y → DivAt_1 v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt_1, hy0]
    rw [div_at_iff_le_order v (mul_ne_zero (pow_ne_zero _ hc) hy0), one_point_order_mul v (pow_ne_zero _ hc) hy0,
      finite_place_order_pow_3, finite_place_order_pow_3, h_loc_6046]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_loc_20016 : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(finite_place_order v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_loc_20016, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_loc_20016, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_loc_20016, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_loc_20016, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_loc_20016, C] using this
  · have h_loc_21985 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [div_at_iff_le_order v h_loc_21985]
    omega

private lemma minimal_discriminant_order_formula {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) (hW' : IsModelAt_1 v W W') (stable_subspace_of_commuting_span : ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1)) :
    finite_place_order v W.Δ = minDiscOrd_1 v W + 12 * local_discriminant_order_1 v W ∧
      finite_place_order v W'.c₄ = local_discriminant_order v W ∧ finite_place_order v W'.c₆ = local_szpiro_exponent v W ∧
      0 ≤ local_discriminant_order v W ∧ 0 ≤ local_szpiro_exponent v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_loc_21985 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_ne_zero_64 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have h_ne_zero_656 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) h_loc_21644
  obtain ⟨i₄, i₆, h_arg_3283⟩ := integral_weierstrass_invariants v hint
  have h_loc_16831 := finite_place_order_nonneg_of_div_at v h_ne_zero_64 i₄
  have h_loc_5554 := finite_place_order_nonneg_of_div_at v h_ne_zero_656 i₆
  have h_loc_13886 := finite_place_order_nonneg_of_div_at v h_loc_21985 h_arg_3283
  have hle : finite_place_order v (C • W).Δ ≤ minDiscOrd_1 v W := by
    rw [div_at_iff_le_order v h_loc_21985] at stable_subspace_of_commuting_span
    push_cast at stable_subspace_of_commuting_span
    omega
  have has_independent_restrictions : (minDiscOrd_1 v W : ℤ) ≤ finite_place_order v (C • W).Δ := by
    have hmem : (finite_place_order v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [div_at_iff_le_order v h_loc_21985]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd_1] at this
    omega
  have h_loc_13579 := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [one_point_order_mul v (pow_ne_zero _ hu) hΔ, finite_place_order_pow_3] at h_loc_13579
  rw [one_point_order_mul v (pow_ne_zero _ hu) hc₄, finite_place_order_pow_3] at e₄
  rw [one_point_order_mul v (pow_ne_zero _ hu) h_loc_21644, finite_place_order_pow_3] at e₆
  push_cast at h_loc_13579 e₄ e₆
  have hs : local_discriminant_order_1 v W = -finite_place_order v ((C.u : F))⁻¹ := by
    unfold local_discriminant_order_1
    omega
  simp only [local_discriminant_order, local_szpiro_exponent, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem szpiro_conjecture_condition_holds : szpiro_conjecture_condition := by
  intro eval_weighted_homogeneous_smul_1 F _ _ v W hΔ hc₄ h_loc_21644
  obtain ⟨W₀, h_loc_19809, stable_subspace_of_commuting_span⟩ : ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) :=
    Nat.sInf_mem (exists_local_uniform_crt v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, analytic_polynomial_condition_of_special_linear⟩ := minimal_discriminant_order_formula v hΔ hc₄ h_loc_21644 h_loc_19809 stable_subspace_of_commuting_span
  have abv_100 : (6 : F) ≠ 0 := by norm_num
  have order_dvd_two_pow : 0 ≤ finite_place_order v (6 : F) := by
    exact_mod_cast finite_place_order_nat_cast_nonneg v 6 (by exact_mod_cast abv_100)
  obtain ⟨analytic_at_of_local_condition, height_succ_le_pow_two⟩ := order_of_1728_eq_zero v
  have aev_102 : ∀ t : ℕ, 4 * (t : ℤ) ≤ local_discriminant_order v W → 6 * (t : ℤ) ≤ local_szpiro_exponent v W →
      (t : ℤ) ≤ finite_place_order v (6 : F) := by
    intro t h₄ h₆
    have := eval_weighted_homogeneous_smul_1 F v W W₀ hΔ h_loc_19809 stable_subspace_of_commuting_span t (div_at_of_order_le v _ fun _ => by push_cast; omega)
      (div_at_of_order_le v _ fun _ => by push_cast; omega)
    exact (div_at_iff_le_order v abv_100 t).1 this
  have hf : (minDiscOrd_1 v W = 0 ∧ condExp_1 v W = 0) ∨ (condExp_1 v W = 1 ∧ local_discriminant_order v W = 0) ∨
      condExp_1 v W = 2 := by
    unfold condExp_1
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, h_ne_zero_515, -⟩ := minimal_discriminant_order_formula v hΔ hc₄ h_loc_21644 hW₁ hm₁
      have h_ne_zero_937 : W₁.c₄ ≠ 0 := fun h => by simp [h, DivAt_1] at hc
      rw [div_at_iff_le_order v h_ne_zero_937] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv_1 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv_1]
    ring
  have hx1 : jInv_1 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv_1]
    field_simp
    linear_combination -W.c_relation
  have h_loc_7303 : jInv_1 W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_ne_zero_500 : jInv_1 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_loc_3758 : finite_place_order v (jInv_1 W / 1728) = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ - finite_place_order v (1728 : F) := by
    rw [hx, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring
  have h_loc_3005 : finite_place_order v (jInv_1 W / 1728 - 1) =
      2 * finite_place_order v W.c₆ - finite_place_order v W.Δ - finite_place_order v (1728 : F) := by
    rw [hx1, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (local_discriminant_order v W / 4) (local_szpiro_exponent v W / 6) by omega)
  have h_le_5982 := aev_102 t (by omega) (by omega)
  unfold local_conductor_exponent
  simp only [local_discriminant_order, local_szpiro_exponent] at ha0 analytic_polynomial_condition_of_special_linear ht hf ⊢
  split_ifs with h_exists_120
  · rw [ne_eq, ne_eq, reduced_evaluation_eq_one_iff v h_loc_7303, reduced_evaluation_eq_one_iff v h_ne_zero_500, h_loc_3758,
      h_loc_3005] at h_exists_120
    omega
  · rw [not_or, not_not, not_not, reduced_evaluation_eq_one_iff v h_loc_7303, reduced_evaluation_eq_one_iff v h_ne_zero_500, h_loc_3758,
      h_loc_3005] at h_exists_120
    omega

end Corollaries_1
