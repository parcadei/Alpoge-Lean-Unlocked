module

public import P.LaurentCurve_M05031
public import P.FgAdjoinAndIsTranscendenceBasis_M89997

@[expose] public section

namespace Corollaries_1

open PowerSeries WeierstrassCurve
open scoped Classical
open WeierstrassCurveField

section Family

variable {K : Type} [Field K] [CharZero K]

private structure ShortWeierstrassReduction (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  is_short_weierstrass : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  a_four_valuation_relation : compatible_specialization W.a₄ W₀.a₄
  constant_coeff_condition_1 : compatible_specialization W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma short_weierstrass_equation {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma ShortWeierstrassReduction.rename_initial_polynomial (hg : ShortWeierstrassReduction W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : compatible_specialization x a) (hy : compatible_specialization y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).plane_interpolation_bound (by
    rw [short_weierstrass_equation hg.short h]
    exact ((hx.pow 3).add (hg.a_four_valuation_relation.mul hx)).add hg.constant_coeff_condition_1)

private lemma ShortWeierstrassReduction.nonsingular_of_specialization (hg : ShortWeierstrassReduction W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : compatible_specialization x a) (hy : compatible_specialization y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.rename_initial_polynomial h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.is_short_weierstrass
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma ShortWeierstrassReduction.laurent_order_y_of_x (hg : ShortWeierstrassReduction W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : laurent_order_condition_1 0 x) : laurent_order_condition_1 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [laurent_order_condition_1])
  obtain ⟨o, ho⟩ := exists_order_of_laurent_ne_zero hy0
  have hrhs : laurent_order_condition_1 0 (y ^ 2) := by
    rw [short_weierstrass_equation hg.short h]
    have hxr := specialize_constant_coeff hx
    exact (((hxr.pow 3).add (hg.a_four_valuation_relation.mul hxr)).add hg.constant_coeff_condition_1).series_condition_at_zero
  unfold laurent_order_condition_1 at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def reduce_affine_point (hg : ShortWeierstrassReduction W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : laurent_order_condition_1 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.nonsingular_of_specialization h.1 (specialize_constant_coeff hx)
        (specialize_constant_coeff (hg.laurent_order_y_of_x h.1 hx)))
    else 0

private lemma specialization_affine_point (hg : ShortWeierstrassReduction W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : compatible_specialization x a)
    (hy : compatible_specialization y b) : reduce_affine_point hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [reduce_affine_point, hx.series_condition_at_zero, ↓reduceDIte]

private lemma point_order_eq_zero (hg : ShortWeierstrassReduction W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ laurent_order_condition_1 0 x) :
    reduce_affine_point hg (.some x y h) = 0 := by
  simp only [reduce_affine_point, hx, ↓reduceDIte]

private lemma specialization_nonsingular_pair (hg : ShortWeierstrassReduction W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (h_loc_9667 : W₀.toAffine.Nonsingular a₂ b₂) (h_loc_1909 : compatible_specialization x₁ a₁) (h_loc_2055 : compatible_specialization y₁ b₁)
    (h_arg_11483 : compatible_specialization x₂ a₂) (h_arg_116 : compatible_specialization y₂ b₂) :
    reduce_affine_point hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ h_loc_9667 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have e₂ := short_weierstrass_equation hg.short h₂.1
  have h_loc_12023 := hg.rename_initial_polynomial h₁.1 h_loc_1909 h_loc_2055
  have h_loc_24776 := hg.rename_initial_polynomial h₂.1 h_arg_11483 h_arg_116
  have r2 : compatible_specialization (2 : LaurentSeries K) 2 := by simpa using compatible_specialization_nat (K := K) 2
  have add_le_mul_add_div : compatible_specialization (3 : LaurentSeries K) 3 := by simpa using compatible_specialization_nat (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [short_weierstrass_neg_y_1 hg.is_short_weierstrass]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [short_weierstrass_neg_y_1 hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [short_weierstrass_neg_y_1 hg.short])]
    apply point_order_eq_zero
    rw [short_curve_add_x hg.short, sub_sub]
    obtain ⟨n, d, c, hs, weighted_product_pos_and_bound, hc, pow_100, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ compatible_specialization n c ∧ c ≠ 0 ∧ compatible_specialization d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have h_loc_7969 : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have h_ne_zero_1195 : b₁ = b₂ := h_loc_2055.plane_interpolation_bound (by rw [h_loc_7969]; exact h_arg_116)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination h_ne_zero_1195 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, short_curve_tangent_slope hg.short hx hy,
          (add_le_mul_add_div.mul (h_loc_1909.pow 2)).add hg.a_four_valuation_relation,
          hg.separable a₁ (by rw [hb] at h_loc_12023; linear_combination -h_loc_12023),
          by simpa [hb] using r2.mul h_loc_2055, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.local_factor_congruence two_ne_zero)
        exact hy (by rw [← h_loc_7969, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have pow_100 : compatible_specialization (x₁ - x₂) 0 := by simpa [H₀.1] using h_loc_1909.fg_adjoin_and_is_transcendence_basis h_arg_11483
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have height_degree_bound_3 : compatible_specialization (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_loc_1909.pow 2).add (h_loc_1909.mul h_arg_11483)).add (h_arg_11483.pow 2)).add hg.a_four_valuation_relation
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at h_loc_12023; linear_combination -h_loc_12023)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (height_degree_bound_3.plane_interpolation_bound (by rw [h]; exact compatible_specialization_zero))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, height_degree_bound_3, hc,
            by simpa [hb, hb₂] using h_loc_2055.add h_arg_116, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, h_loc_2055.fg_adjoin_and_is_transcendence_basis h_arg_116, ?_, pow_100, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact quotient_square_not_integral weighted_product_pos_and_bound hc pow_100 hd (h_loc_1909.add h_arg_11483)
  · have h_loc_10383 : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [short_weierstrass_neg_y_1 hg.is_short_weierstrass]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [short_weierstrass_neg_y_1 hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨h_loc_1909.plane_interpolation_bound (by rw [hx]; exact h_arg_11483), h_loc_2055.plane_interpolation_bound (by rw [hy]; exact h_arg_116.exi_106)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some h_loc_10383]
    have derivation_residue_set : compatible_specialization (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have h_ne_zero_1195 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at h_loc_12023
            linear_combination h_loc_12023 - h_loc_24776
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have analytic_polynomial_condition_of_special_linear : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← h_ne_zero_1195, hb', neg_zero]
        rw [short_curve_tangent_slope hg.is_short_weierstrass ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (h_loc_2055.plane_interpolation_bound (by rw [hy]; exact h_arg_116.exi_106))
          rw [short_curve_tangent_slope hg.short hx hy]
          exact ((add_le_mul_add_div.mul (h_loc_1909.pow 2)).add hg.a_four_valuation_relation).hol_100 (r2.mul h_loc_2055) analytic_polynomial_condition_of_special_linear
        · have hD : compatible_specialization (y₁ + y₂) (2 * b₁) := by
            have h' := h_loc_2055.add h_arg_116
            rw [← h_ne_zero_1195] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.local_factor_congruence analytic_polynomial_condition_of_special_linear
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have height_degree_bound_3 : compatible_specialization (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_loc_1909.pow 2).add (h_loc_1909.mul h_arg_11483)).add (h_arg_11483.pow 2)).add hg.a_four_valuation_relation
            rw [← ha] at h'
            convert h' using 1
            ring
          exact height_degree_bound_3.hol_100 hD analytic_polynomial_condition_of_special_linear
      · have hx : x₁ ≠ x₂ := fun hx => ha (h_loc_1909.plane_interpolation_bound (by rw [hx]; exact h_arg_11483))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (h_loc_2055.fg_adjoin_and_is_transcendence_basis h_arg_116).hol_100 (h_loc_1909.fg_adjoin_and_is_transcendence_basis h_arg_11483) (sub_ne_zero.2 ha)
    apply specialization_affine_point
    · rw [short_curve_add_x hg.short, short_curve_add_x hg.is_short_weierstrass]
      exact ((derivation_residue_set.pow 2).fg_adjoin_and_is_transcendence_basis h_loc_1909).fg_adjoin_and_is_transcendence_basis h_arg_11483
    · rw [short_curve_add_y hg.short, short_curve_add_y hg.is_short_weierstrass]
      exact ((derivation_residue_set.mul ((((derivation_residue_set.pow 2).fg_adjoin_and_is_transcendence_basis h_loc_1909).fg_adjoin_and_is_transcendence_basis h_arg_11483).fg_adjoin_and_is_transcendence_basis h_loc_1909)).add h_loc_2055).exi_106

private lemma specialization_of_nonintegral_sum (hg : ShortWeierstrassReduction W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h_loc_9667 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ laurent_order_condition_1 0 x₁) (h_arg_11483 : compatible_specialization x₂ a₂) (h_arg_116 : compatible_specialization y₂ b₂) :
    reduce_affine_point hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ h_loc_9667 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have r2 : compatible_specialization (2 : LaurentSeries K) 2 := by simpa using compatible_specialization_nat (K := K) 2
  have add_le_mul_add_div : compatible_specialization (3 : LaurentSeries K) 3 := by simpa using compatible_specialization_nat (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [laurent_order_condition_1])
  obtain ⟨o, ho⟩ := exists_order_of_laurent_ne_zero hx0
  have h_le_1001 : o < 0 := by
    unfold laurent_order_condition_1 at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have h_loc_5103 : laurent_order_condition_1 o x₁ := ho.ge
  have h_loc_12052 : laurent_order_condition_1 o x₂ := h_arg_11483.series_condition_at_zero.mono h_le_1001.le
  have dA := hg.a_four_valuation_relation.series_condition_at_zero
  have h_le_1636 := hg.constant_coeff_condition_1.series_condition_at_zero
  have h_loc_17760 := h_arg_116.series_condition_at_zero
  have d2 := r2.series_condition_at_zero
  have d3 := add_le_mul_add_div.series_condition_at_zero
  obtain ⟨q, hq, h_loc_22326⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have h_mem_588 : laurent_order_condition_1 o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul h_loc_5103).mono (by omega)).add (h_le_1636.mono h_le_1001.le)
    have h_loc_14487 : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine order_top_eq_of_coeff_ne_zero ((show laurent_order_condition_1 (3 * o) (x₁ ^ 3) from h_loc_14487.ge).add
        (h_mem_588.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, h_mem_588.local_approximation_of_place_bounds (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne h_loc_14487
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := exists_order_of_laurent_ne_zero hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have tan_101 : q < o := by omega
  have h_loc_14359 : laurent_order_condition_1 q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ h_arg_11483.series_condition_at_zero
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine order_top_eq_of_coeff_ne_zero (h_loc_5103.fg_adjoin_and_is_transcendence_basis h_loc_12052) ?_
    rw [HahnSeries.coeff_sub, h_arg_11483.series_condition_at_zero.local_approximation_of_place_bounds h_le_1001, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, specialization_eq_lo_mul_exp⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have differential_system_pairing : laurent_order_condition_1 (-o) i := by
    rw [specialization_eq_lo_mul_exp]
    exact (order_top_inv hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [specialization_eq_lo_mul_exp]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply specialization_affine_point
  · rw [Affine.slope_of_X_ne hx, short_curve_add_x hg.short, div_eq_mul_inv, ← specialization_eq_lo_mul_exp]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have matrix_directional_derivative : laurent_order_condition_1 q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_loc_5103).mono (by omega)).add (h_le_1636.mono (by omega))).fg_adjoin_and_is_transcendence_basis
        (((d2.mul h_loc_14359).mul h_loc_17760).mono (by omega))).add ((h_arg_116.pow 2).series_condition_at_zero.mono
          (by omega))).add (((d3.mul h_loc_5103).mul (h_arg_11483.pow 2).series_condition_at_zero).mono (by omega))
        |>.fg_adjoin_and_is_transcendence_basis ((r2.mul (h_arg_11483.pow 3)).series_condition_at_zero.mono (by omega))
    simpa only [add_zero] using
      h_arg_11483.add (compatible_specialization_zero_of_positive_order (((matrix_directional_derivative.mul differential_system_pairing).mul differential_system_pairing).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, short_curve_add_y hg.short, div_eq_mul_inv, ← specialization_eq_lo_mul_exp]
    have h_loc_18248 : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [h_loc_18248]
    have h_loc_13159 : laurent_order_condition_1 (-o + -o + -o) (i * i * i) := (differential_system_pairing.mul differential_system_pairing).mul differential_system_pairing
    have weighted_characteristic_integral : laurent_order_condition_1 (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul h_loc_5103).mono (by omega)).add (h_le_1636.mono (by omega))).add
        ((((d3.mul h_loc_5103).mul h_loc_5103).mul h_arg_11483.series_condition_at_zero).mono (by omega))).fg_adjoin_and_is_transcendence_basis
          (((d3.mul h_loc_5103).mul (h_arg_11483.pow 2).series_condition_at_zero).mono (by omega))).add
        ((h_arg_11483.pow 3).series_condition_at_zero.mono (by omega))
    have hypersurface_presentation_inr : laurent_order_condition_1 o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_loc_5103).mono (by omega)).add (h_le_1636.mono (by omega))).add
        ((h_arg_116.pow 2).series_condition_at_zero.mono (by omega))).add
          (((d3.mul h_loc_5103).mul (h_arg_11483.pow 2).series_condition_at_zero).mono (by omega))).fg_adjoin_and_is_transcendence_basis
        ((r2.mul (h_arg_11483.pow 3)).series_condition_at_zero.mono (by omega))
    have polynomial_bound_transform : laurent_order_condition_1 (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((h_loc_14359.fg_adjoin_and_is_transcendence_basis (h_loc_17760.mono (by omega))).mul hypersurface_presentation_inr).add
        (((d2.mul (h_arg_116.pow 2).series_condition_at_zero).mul h_loc_14359).mono (by omega))
    have r₁ := compatible_specialization_zero_of_positive_order ((weighted_characteristic_integral.mul h_loc_13159).mono (by omega))
    have r₂ := compatible_specialization_zero_of_positive_order ((polynomial_bound_transform.mul h_loc_13159).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (h_arg_116.add ((r2.mul h_arg_116).mul r₁)).fg_adjoin_and_is_transcendence_basis r₂

private lemma reduction_add_affine (hg : ShortWeierstrassReduction W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h_arg_11483 : compatible_specialization x₂ a₂) (h_arg_116 : compatible_specialization y₂ b₂) :
    reduce_affine_point hg (P + .some x₂ y₂ h₂) = reduce_affine_point hg P + reduce_affine_point hg (.some x₂ y₂ h₂) := by
  have h_loc_9667 := hg.nonsingular_of_specialization h₂.1 h_arg_11483 h_arg_116
  rw [specialization_affine_point hg h₂ h_loc_9667 h_arg_11483 h_arg_116]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change reduce_affine_point hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact specialization_affine_point hg h₂ h_loc_9667 h_arg_11483 h_arg_116
  · by_cases hx : laurent_order_condition_1 0 x₁
    · have h_loc_1909 := specialize_constant_coeff hx
      have h_loc_2055 := specialize_constant_coeff (hg.laurent_order_y_of_x h₁.1 hx)
      have h₁₀ := hg.nonsingular_of_specialization h₁.1 h_loc_1909 h_loc_2055
      rw [specialization_affine_point hg h₁ h₁₀ h_loc_1909 h_loc_2055]
      exact specialization_nonsingular_pair hg h₁ h₂ h₁₀ h_loc_9667 h_loc_1909 h_loc_2055 h_arg_11483 h_arg_116
    · rw [point_order_eq_zero hg h₁ hx, zero_add]
      exact specialization_of_nonintegral_sum hg h₁ h₂ h_loc_9667 hx h_arg_11483 h_arg_116

private lemma laurent_curve_good_reduction (j₀ : ℤ) :
    ShortWeierstrassReduction (laurent_curve K j₀) (weierstrass_curve_of_j_parameter j₀ (0 : K)) := by
  have representation_comp_vars : compatible_specialization (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have h_loc_11116 : compatible_specialization (-27 : LaurentSeries K) (-27) := by
    simpa using (compatible_specialization_nat (K := K) 27).exi_106
  have h_loc_14958 : compatible_specialization (-54 : LaurentSeries K) (-54) := by
    simpa using (compatible_specialization_nat (K := K) 54).exi_106
  by_cases h : j₀ = 1728
  · refine ⟨by simp [laurent_curve, weierstrass_curve_of_j_parameter, h], by simp [weierstrass_curve_of_j_parameter, h], ?_, ?_, ?_⟩ <;>
      simp only [laurent_curve, weierstrass_curve_of_j_parameter, h, ↓reduceIte]
    · exact h_loc_11116
    · exact h_loc_14958.mul representation_comp_vars
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have h_le_5742 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using h_le_5742
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [laurent_curve, weierstrass_curve_of_j_parameter, h], by simp [weierstrass_curve_of_j_parameter, h], ?_, ?_, ?_⟩ <;>
      simp only [laurent_curve, weierstrass_curve_of_j_parameter, h, ↓reduceIte]
    · exact h_loc_11116.mul representation_comp_vars
    · exact h_loc_14958
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem prime_field_matrix_bound : laurent_multiple_x_power_series_lift := by
  intro K _ _ j₀ p T x₁ hp five_le_prime_1 hT hx
  have := Fact.mk hp
  have hg := laurent_curve_good_reduction (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have reindex_sum_matrix : compatible_specialization x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := specialize_constant_coeff (hg.laurent_order_y_of_x h.1 reindex_sum_matrix.series_condition_at_zero)
  have hmul : ∀ k : ℕ, reduce_affine_point hg (k • Affine.Point.some x y h) =
      k • reduce_affine_point hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, reduction_add_affine hg _ h reindex_sum_matrix ry, ih]
  have hpT : p • reduce_affine_point hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have eva_108 : reduce_affine_point hg (Affine.Point.some x y h) ≠ 0 := by
    rw [specialization_affine_point hg h (hg.nonsingular_of_specialization h.1 reindex_sum_matrix ry) reindex_sum_matrix ry]
    exact Affine.Point.some_ne_zero _
  have h_loc_11950 : addOrderOf (reduce_affine_point hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT eva_108
  refine ⟨reduce_affine_point hg (.some x y h), h_loc_11950, fun k matrix_comparison_of_local_data hkp => ?_⟩
  have hk : k • reduce_affine_point hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [h_loc_11950] at hdvd
    exact absurd (Nat.le_of_dvd matrix_comparison_of_local_data hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : laurent_order_condition_1 0 u
  · obtain ⟨F, hF, hF0⟩ := specialize_constant_coeff hu
    have exists_uniform_power_eq := specialize_constant_coeff hu
    have is_analytic_over_of_involution_preserving := specialize_constant_coeff (hg.laurent_order_y_of_x huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [specialization_affine_point hg huv (hg.nonsingular_of_specialization huv.1 exists_uniform_power_eq is_analytic_over_of_involution_preserving) exists_uniform_power_eq is_analytic_over_of_involution_preserving]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (point_order_eq_zero hg huv hu) hk

end Corollaries_1
