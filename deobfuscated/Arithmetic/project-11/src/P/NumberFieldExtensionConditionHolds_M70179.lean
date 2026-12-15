import P.Value_M39105
import P.ValuationExpansionEq_M45223

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

private theorem mul_derivation_zpow {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]
    (D : Derivation Alg_100 Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem weighted_derivation_cancel_powers {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (D : Derivation Alg_100 Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := mul_derivation_zpow D hz hD n
  have h2 := mul_derivation_zpow D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem number_field_extension_condition_holds_9 : number_field_extension_condition_21 := by
  intro Ω _ _ C v b e j w wed_100 hw
  have : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω := v
  have h_mem_1051 : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := ExplicitBounds_1.plane_coordinate_type.rat_func_derivation Alg_100 z
  have hzs := ExplicitBounds_1.plane_coordinate_type.padic_complex_valuation_bound P
  have hDz : D z = 1 := ExplicitBounds_1.plane_coordinate_type.rat_func_derivation_self_1 hzs
  have h_loc_8439 : z ≠ 0 := P.uniformizer_spec.2.2
  have h_loc_12225 : v.1 z = exp (-1 : ℤ) := P.uniformizer_spec.1
  have h_loc_21949 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, h_loc_12225, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap Alg_100 Ω b with h_arg_5451
  set c := C.d z
  have h_loc_18780 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [ExplicitBounds_1.plane_coordinate_type.derivation_eq_smul_rat_func hzs C.d]
    rfl
  have hne_103 : D x = D C.t := by
    rw [h_arg_5451, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [hne_103, ← h_loc_18780, C.degree_eq_one]
  have hvx : v.1 x = exp (-(e : ℤ)) := wed_100.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have h_loc_18095 : P.valuation_pow_degree_le_of_total_degree_le x = e := by
    rw [has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h_mem_1051, hvx, log_exp, neg_neg]
  have hn : ((P.valuation_pow_degree_le_of_total_degree_le x : ℤ) : Alg_100) ≠ 0 := by
    rw [h_loc_18095]; exact_mod_cast wed_100.1.ne'
  obtain ⟨h_loc_20970, h_loc_16126⟩ := ExplicitBounds_1.plane_coordinate_type.valuation_derivative_eq_sub_one P hx0 hn
  have h_loc_9488 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← h_mem_1051, P.valuation_eq_exp_neg_valuation_exponent h_loc_20970, h_loc_16126, h_loc_18095, neg_sub]
  obtain ⟨w₁, h_arg_6476, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, h_loc_21949, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, h_arg_1202, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, h_loc_21949, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
  have h_le_2127 : v.1 (D w₁) ≤ 1 := ExplicitBounds_1.plane_coordinate_type.valuation_derivation_le_one P h_arg_6476.le
  have h_le_2789 : v.1 (D x₁) ≤ 1 := ExplicitBounds_1.plane_coordinate_type.valuation_derivation_le_one P h_arg_1202.le
  set E := (e : Ω) * x * D w - j * w * D x with h_arg_13479
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := weighted_derivation_cancel_powers D h_loc_8439 hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [h_arg_13479, hww, hxx, this]

  have h_le_3177 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, h_loc_21949, h_loc_21949, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, h_arg_1202, mul_one, ← map_natCast (algebraMap Alg_100 Ω)]
      exact mul_le_one' (has_bounded_polynomial_representation.V.valuation_algebra_map_le_one_3 P _) h_le_2127
    · rw [map_mul, map_mul, h_arg_6476, mul_one, ← map_intCast (algebraMap Alg_100 Ω)]
      exact mul_le_one' (has_bounded_polynomial_representation.V.valuation_algebra_map_le_one_3 P _) h_le_2789
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [h_loc_18780, h_arg_13479]
    linear_combination (↑e * x * D w) * hc
  have height_bound_prod : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← h_loc_9488, ← map_mul, hgoal]
    exact h_le_3177
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans height_bound_prod
  rw [← exp_add, exp_le_exp] at this
  omega

end ExplicitBounds_1.NumberFieldPlaces_1
