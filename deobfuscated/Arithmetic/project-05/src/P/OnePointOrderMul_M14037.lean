module
public import P.FinitePlaceOrder_M44073
import P.LogHeightNatCastLeFinrankMulLog_M97056
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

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

private lemma order_of_1728_eq_zero : 0 ≤ finite_place_order v (1728 : F) ∧ finite_place_order v (1728 : F) ≤ 6 * finite_place_order v (6 : F) := by
  have h_loc_8971 := finite_place_order_nat_cast_nonneg v 27 (by norm_num)
  have h1728 := finite_place_order_nat_cast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (finite_place_order v) h
  rw [one_point_order_mul v (by norm_num) (by norm_num), finite_place_order_pow_3] at h'
  push_cast at h_loc_8971 h1728 h'
  constructor <;> omega

private lemma exists_local_uniform_crt (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_loc_19816 : finite_place_order v ϖ = 1 := by simp [finite_place_order, hϖ]
  set N : ℕ := (finite_place_order v W.a₁).natAbs + (finite_place_order v W.a₂).natAbs + (finite_place_order v W.a₃).natAbs +
    (finite_place_order v W.a₄).natAbs + (finite_place_order v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ h_ne_zero_1094
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ finite_place_order v y → DivAt_1 v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt_1, hy0]
    rw [div_at_iff_le_order v (mul_ne_zero (pow_ne_zero _ hc) hy0), one_point_order_mul v (pow_ne_zero _ hc) hy0,
      finite_place_order_pow_3, finite_place_order_pow_3, h_loc_19816]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_loc_20016 : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(finite_place_order v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, h_loc_20016, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, h_loc_20016, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, h_loc_20016, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, h_loc_20016, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, h_loc_20016, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have h_loc_21985 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [div_at_iff_le_order v h_loc_21985]
    omega

private lemma minimal_discriminant_order_formula {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) (hW' : IsModelAt_1 v W W') (stable_subspace_of_commuting_span : ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1)) :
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
  exact ⟨by omega, by omega⟩

private lemma local_conductor_exponent_nonneg {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) : 0 ≤ local_conductor_exponent v W := by
  obtain ⟨W₀, h_loc_19809, stable_subspace_of_commuting_span⟩ : ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) :=
    Nat.sInf_mem (exists_local_uniform_crt v W hΔ)
  obtain ⟨ha0, analytic_polynomial_condition_of_special_linear⟩ := minimal_discriminant_order_formula v hΔ hc₄ h_loc_21644 h_loc_19809 stable_subspace_of_commuting_span
  obtain ⟨analytic_at_of_local_condition, -⟩ := order_of_1728_eq_zero v
  unfold local_conductor_exponent
  omega

private lemma normalized_j_invariant_formulas {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    jInv_1 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      jInv_1 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [jInv_1]; ring, ?_⟩
  rw [jInv_1]
  field_simp
  linear_combination -W.c_relation

private lemma normalized_j_ne_zero_ne_one {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) : jInv_1 W / 1728 ≠ 0 ∧ jInv_1 W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := normalized_j_invariant_formulas hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma j_invariant_order_formula {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) :
    finite_place_order v (jInv_1 W / 1728) = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ - finite_place_order v (1728 : F) ∧
      finite_place_order v (jInv_1 W / 1728 - 1) = 2 * finite_place_order v W.c₆ - finite_place_order v W.Δ - finite_place_order v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := normalized_j_invariant_formulas hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring
  · rw [hx1, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring

private lemma local_invariants_zero_of_order_zero {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0)
    (wed_100 : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → finite_place_order v x = 0) :
    minDiscOrd_1 v W = 0 ∧ condExp_1 v W = 0 ∧ local_discriminant_order v W = 0 ∧ local_szpiro_exponent v W = 0 ∧
      local_conductor_exponent v W = 0 ∧ finite_place_order v (6 : F) = 0 ∧ v.valuation F (jInv_1 W / 1728) = 1 ∧
      v.valuation F (jInv_1 W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], DivAt_1 v x 0 :=
    fun x hx => div_at_of_order_le v 0 fun h0 => by rw [wed_100 x hx h0]; simp
  have hW : IsModelAt_1 v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have h_loc_13886 := wed_100 _ (by simp) hΔ
  have h_loc_16831 := wed_100 _ (by simp) hc₄
  have h_loc_5554 := wed_100 _ (by simp) h_loc_21644
  have order_dvd_two_pow := wed_100 _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have stable_subspace_of_commuting_span : minDiscOrd_1 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [div_at_iff_le_order v hΔ, h_loc_13886]
    norm_num
  obtain ⟨analytic_at_of_local_condition, height_succ_le_pow_two⟩ := order_of_1728_eq_zero v
  have hs : local_discriminant_order_1 v W = 0 := by simp [local_discriminant_order_1, h_loc_13886, stable_subspace_of_commuting_span]
  obtain ⟨hx0, h_ne_zero_906⟩ := normalized_j_ne_zero_ne_one hΔ hc₄ h_loc_21644
  obtain ⟨h_loc_3758, h_loc_3005⟩ := j_invariant_order_formula v hΔ hc₄ h_loc_21644
  refine ⟨stable_subspace_of_commuting_span, by simp [condExp_1, stable_subspace_of_commuting_span], by simp [local_discriminant_order, h_loc_16831, hs],
    by simp [local_szpiro_exponent, h_loc_5554, hs], ?_, order_dvd_two_pow, ?_, ?_⟩
  · simp only [local_conductor_exponent, local_discriminant_order, local_szpiro_exponent, h_loc_16831, h_loc_5554, hs, stable_subspace_of_commuting_span]
    omega
  · rw [reduced_evaluation_eq_one_iff v hx0, h_loc_3758]
    omega
  · rw [reduced_evaluation_eq_one_iff v h_ne_zero_906, h_loc_3005]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_to_add_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_finite_place (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have wed_100 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow,
    Real.log_zpow, unzero_to_add_eq_log wed_100, finite_place_order]
  push_cast
  ring

private lemma finite_place_product_formula {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma finite_place_log_sum {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, height_bound_prod⟩ := finite_place_product_formula hx
  have h_loc_24996 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [log_norm_finite_place v hx, neg_neg]
  rw [h_loc_24996]
  refine ⟨hfin.subset fun v wed_100 => ?_, ?_⟩
  · intro h1
    apply wed_100
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), height_bound_prod, Real.log_inv,
      neg_neg]

private lemma finite_place_order_sum_nat_cast (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (finite_place_order v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (finite_place_order v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := finite_place_log_sum hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma finite_support_place_order (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ finite_place_order v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (finite_place_log_sum hx).1.subset fun v wed_100 => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast wed_100.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma finite_places_nonzero_order (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ finite_place_order v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => finite_support_place_order x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma finsum_eq_sum_of_support_subset_2 {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v wed_100 => by
    by_contra hS
    exact wed_100 (h v hS)

open scoped Classical in
private lemma logarithmic_radical_eq_sum (x : F) :
    logarithmicRadical_1 x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logarithmicRadical_1, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma log_radical_neg_one_le : logarithmicRadical_1 (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := finite_place_order_sum_nat_cast (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (finite_place_order v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (finite_place_order v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have ist_100 := finite_place_order_nat_cast_nonneg v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at ist_100
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        finite_place_order v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, reduced_evaluation_eq_one_iff v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ finite_place_order v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast ist_100) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v wed_100 => (exists_ad_nilpotent_eigenvector_of_row_pairings v).2 wed_100) hfin fun v => (exists_ad_nilpotent_eigenvector_of_row_pairings v).1
  rw [hsum, ← logarithmic_radical_eq_sum] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma normalized_conductor_sum_bound (h_loc_6968 : local_conductor_szpiro_inequality) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (h_loc_21644 : W.c₆ ≠ 0) :
    logarithmicRadical_1 (jInv_1 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        logTameCond_1 W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (finite_places_nonzero_order
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → finite_place_order v x = 0 := by
    intro v wed_100 x hx h0
    rw [hS, Set.Finite.mem_toFinset] at wed_100
    by_contra h
    exact wed_100 ⟨x, hx, h0, h⟩
  have z := fun v wed_100 => local_invariants_zero_of_order_zero v hΔ hc₄ h_loc_21644 (hout v wed_100)
  have eval_zero_combination_eq_sq : ((6 : ℕ) : F) = 6 := by norm_num
  have dominates_ackermann_of_graded_generators := (finite_place_order_sum_nat_cast (F := F) 6 (by norm_num)).2
  rw [eval_zero_combination_eq_sq] at dominates_ackermann_of_graded_generators
  rw [finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.2.2.2.2.1]] at dominates_ackermann_of_graded_generators
  have variable_degree_and_coeff_le := logarithmic_radical_eq_sum (jInv_1 W / 1728)
  rw [finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.2.2.2.2.2]] at variable_degree_and_coeff_le
  rw [finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.2.2.2.1],
    finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.2.1],
    finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.2.2.1], logTameCond_1,
    finsum_eq_sum_of_support_subset_2 S fun v wed_100 => by simp [(z v wed_100).2.1]]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v ∈ S,
      (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨ v.valuation F (jInv_1 W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (condExp_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((finite_place_order v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := h_loc_6968 F v W hΔ hc₄ h_loc_21644
    split_ifs at h ⊢ with hc
    · have h' : (local_conductor_exponent v W : ℝ) + 1 ≤
          local_discriminant_order v W + local_szpiro_exponent v W + (condExp_1 v W : ℝ) + 4 * finite_place_order v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (local_conductor_exponent v W : ℝ) + 0 ≤
          local_discriminant_order v W + local_szpiro_exponent v W + (condExp_1 v W : ℝ) + 4 * finite_place_order v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← variable_degree_and_coeff_le, dominates_ackermann_of_graded_generators] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_conductor_local_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast local_conductor_exponent_nonneg v hΔ hc₄ h_loc_21644)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section number_field_zeta_condition

variable {F : Type} [Field F] [NumberField F]

private lemma height_modular_constant_le : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := w_arith.V.ArithmeticReduction.log_height_nat_cast_le_finrank_mul_log F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma height_j_sub_log_le (W : WeierstrassCurve F) :
    ht (jInv_1 W) - log 1728 ≤ ht (jInv_1 W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : jInv_1 W = jInv_1 W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (jInv_1 W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := height_modular_constant_le (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end number_field_zeta_condition

private lemma log_two_add_eight_log_six_le : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem weierstrass_exponential_bound : degree_error_bound_of_szpiro_estimates := by
  intro d ε C hε h_le_8804 h_loc_14065 h_loc_6968 h_loc_8148 h_loc_4021 F _ _ hd W hΔ
  have hT : 0 ≤ logTameCond_1 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_le_5368 := log_two_add_eight_log_six_le
  have exc_100 : 0 < log 2 := Real.log_pos one_lt_two
  have h_loc_11107 : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h_le_8220 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_loc_6180 : (0 : ℝ) ≤ 1 + ε := by linarith
  have h_loc_1329 : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := h_loc_14065 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := log_radical_neg_one_le (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn h_loc_6180]
  by_cases commuting_matrix_polynomial_relation : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_loc_4021 F W hΔ commuting_matrix_polynomial_relation
    have hj : ht (jInv_1 W) - log 1728 ≤ 0 := by
      rcases commuting_matrix_polynomial_relation with h4 | abv_100
      · have : jInv_1 W = 0 := by simp [jInv_1, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : jInv_1 W = 1728 := by
          rw [jInv_1, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * abv_100 + 0 * abv_100
        rw [this]
        linarith [height_modular_constant_le (F := F)]
    have hmax : max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) ≤ 5 * logTameCond_1 W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax h_loc_1329
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le h_le_8220, mul_nonneg hε.le exc_100.le]
  · obtain ⟨hc₄, h_loc_21644⟩ := not_or.mp commuting_matrix_polynomial_relation
    obtain ⟨hx0, h_ne_zero_906⟩ := normalized_j_ne_zero_ne_one hΔ hc₄ h_loc_21644
    have hA := h_loc_14065 F hd (jInv_1 W / 1728) hx0 (sub_ne_zero.mp h_ne_zero_906)
    obtain ⟨map_zeta_ratio, hZ2, h_loc_23581⟩ := h_loc_8148 F W hΔ hc₄ h_loc_21644
    have hS := normalized_conductor_sum_bound h_loc_6968 W hΔ hc₄ h_loc_21644
    have hG := log_conductor_local_bound W hΔ hc₄ h_loc_21644
    have hj := height_j_sub_log_le W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (jInv_1 W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + logTameCond_1 W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS h_loc_6180]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (logTameCond_1 W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB h_loc_6180]
    have hmax : max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) ≤ H := max_le map_zeta_ratio (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax h_loc_1329, mul_le_mul_of_nonneg_left hk h_loc_6180]

end Corollaries_1
