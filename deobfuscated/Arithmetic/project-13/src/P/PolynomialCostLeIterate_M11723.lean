import P.FinitePolynomialHeightEstimate_M71893
import P.UniformNumberFieldTupleEstimate_M91207
import P.CoordinateGrowthCompSevenIndex_M84219
import P.LogarithmicRadicalNonneg_M42151
import P.IdealEstimateLinearIndependence_M77753
import P.FilteredModelLiftAbsorb_M71358
import P.LogExpPolynomialBound_M74499

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open NumberField Module MvPolynomial ridout_form_condition ridout_form_condition.ValuationOperatorBounds

private lemma cubic_eq_monomial_difference (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma cubic_coeff_house_le_one {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [cubic_eq_monomial_difference, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem abc_of_cubic_estimate {e₀ n B : ℕ} (complex_function_pairing : polynomial_height_estimate 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    arithmetic_approximation_bound (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (discriminant_and_growth_bounds e₀ F).2.2.2.2 B
  have hN := logarithmic_radical_nonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : AbcStatement_1.ht ((a : F) / b) < hom_congruence_of_trace_nondegenerate e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefree_cubic F
  have exi_115 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, analytic_polynomial_condition_of_special_linear, sub_eq_zero, hab]
  have key := complex_function_pairing F _ 0 hhom hsq le_rfl cubic_coeff_house_le_one a b analytic_polynomial_condition_of_special_linear exi_115 (by simpa using hlt)
  have h_loc_1568 := cubic_radical_le_log_radical a b ha0 analytic_polynomial_condition_of_special_linear hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have h_loc_3471 : AbcStatement_1.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcStatement_1.logarithmicRadical_1 ((a : F) / b) := calc
    AbcStatement_1.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcStatement_1.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans h_loc_1568) (by positivity)
  linarith

private lemma log_pow_le_factorial_mul (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem polynomial_cost_le_iterate (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    hom_congruence_of_trace_nondegenerate e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with h_arg_11332
  set L : ℝ := Real.log |(discr F : ℝ)| with h_arg_4416
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [h_arg_11332]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have h_le_6417 : d ≤ 2 * (1 + L) := finrank_le_log_discr F
  have ten_101 := log_pow_le_factorial_mul e₀ exists_normalized_moment_derivative
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold hom_congruence_of_trace_nondegenerate log_discriminant
  rw [← h_arg_11332, ← h_arg_4416]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg exists_normalized_moment_derivative])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem one_le_polynomial_height_bound {n : ℕ} (hn : 0 < n) : 1 ≤ polynomial_height_bound_2 n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.PrimeResidueEstimates.residue_index; omega) 2)

variable (slope : AlmostSuperadditiveObservable)
include slope

theorem polynomial_degree_height_estimate {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    uniform_number_field_estimate (fun F _ _ ι κ _ _ => arithmetic_polynomial_bound_condition_1 F ι κ) (polynomial_height_bound_2 n) n a (polynomial_degree_bound_sequence n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  arithmetic_polynomial_degree_estimate (one_le_polynomial_height_bound hn) ideal_estimate_linear_independence hn hna
    (house_bound_of_field_data (one_le_polynomial_height_bound hn) linear_independence_holds hn h₃
      (ConstantTuple_1.PolynomialCoordinates_4.Over.local_polynomial_weight_estimate hn (sq h₃) (finite_polynomial_height_estimate_1 slope (sq (sq h₃)))))

theorem matrix_height_approximation {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    polynomial_height_estimate q (1 / (t + 1)) (polynomial_height_bound_2 (trace_congruence_successor_bound q t)) (iteration_bound_of_degree_parameters q t) :=
  matrix_coordinate_complexity_bound (one_le_polynomial_height_bound (Nat.succ_pos _))
      (CommonFormallyEtaleHypersurfaceChart.Data_1.polynomial_condition_of_independence ideal_estimate_linear_independence linear_independence_holds)
    _ _ _ _ q t hq (computable_polynomial_degree_estimate q)
    (polynomial_degree_height_estimate slope (Nat.succ_pos _) (le_max_right _ _))

theorem reciprocal_parameter_bound (t : ℕ) : arithmetic_approximation_bound (1 / (t + 1)) (trace_congruence_degree_bound t) (trace_congruence_polynomial_degree_bound t) :=
  abc_of_cubic_estimate (matrix_height_approximation slope le_rfl (t + 1))

theorem vojta_bound_for_iterated_growth : vojta_bound_condition combined_growth_factorial_bound :=
  fun t _ F _ _ _ x h0 h1 =>
  (reciprocal_parameter_bound slope t F x h0 h1).trans (add_le_add le_rfl (polynomial_cost_le_iterate _ _ F))

end w_arith.AllDegreesForm_1.LieFactorIsomorphism

end

end

namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open E E.finite_set_log_bound translated_modular_norm ridout_form_condition ridout_form_condition.ValuationOperatorBounds NumberField
open AbcStatement_1 (tower_1)

open triple_place_condition (filtered_model_lift_absorb filtered_model_lift_of_le_pow_1)
open Tow_100 (filtered_lift_pow)

theorem polynomial_height_le_pow_two {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : polynomial_height_bound_2 n ≤ 2 ^ (3 * x + 56) :=
  calc polynomial_height_bound_2 n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((PrimeSumEstimates.residue_index_mul_le h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem model_lift_of_degree_bound {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : rooted_direction_relation 0 (2 * x + 100) 0 k) : rooted_direction_relation 0 (36 * x + 460) 0 (polynomial_degree_bound_sequence n a k) := by
  have c := @nat_bound_of_large_parameter 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold polynomial_degree_bound_sequence degree_bound_of_function Tow_100.recursive_index_bound local_polynomial_weight polynomial_degree_bound_22 scaled_cube_pow_height_bound
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : rooted_direction_relation 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : rooted_direction_relation 0 (9 * x + 145) 0 (weighted_order_bound.log_card_bound b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    filtered_model_lift_absorb (filtered_lift_pow
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize weighted_order_bound.log_card_bound b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @nat_bound_of_large_parameter 0 (9 * x + 145) (by omega)
  have h2 : rooted_direction_relation 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := triple_place_condition.filtered_lift_comparison_constant (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (filtered_model_lift_absorb (filtered_lift_pow h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).prime_condition_change_point
  have m := ((filtered_model_lift_absorb (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((filtered_model_lift_absorb (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := filtered_model_lift_absorb (filtered_lift_pow Q (polynomial_height_le_pow_two h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @nat_bound_of_large_parameter 0 (36 * x + 420) (by omega) 1
  have A := filtered_model_lift_absorb (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := filtered_model_lift_absorb (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact filtered_model_lift_absorb ((A'.mul (((A.mul (((M.add u).mul (filtered_model_lift_absorb T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem exists_bounded_filtered_model_lift {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    trace_congruence_degree_bound t ≤ 2 ^ (3 * l + 83) ∧ rooted_direction_relation 0 (36 * l + 784) 10 (trace_congruence_polynomial_degree_bound t) := by
  have eval_sum_smul_basis : polynomial_size_bound_add_three 3 = 61 := rfl
  have el : six_mul_shifted_parameter_product 61 3 (t + 1) = l := by rw [six_mul_shifted_parameter_product, ← hl]; ring
  have hr₂ : 2 * marked_ideal_order 3 (t + 1) ≤ l := by rw [marked_ideal_order]; omega
  have hy : 20 ≤ l := by omega
  rw [trace_congruence_degree_bound, trace_congruence_polynomial_degree_bound, iteration_bound_of_degree_parameters, degree_parameter_bound, trace_congruence_successor_bound, CommonFormallyEtaleHypersurfaceChart.computable_iteration_bound_1, CommonFormallyEtaleHypersurfaceChart.matrix_degree_bound_1,
      CommonFormallyEtaleHypersurfaceChart.polynomial_complexity_bound_of_functions, combined_polynomial_complexity_bound, eval_sum_smul_basis, el]
  clear hl el
  generalize marked_ideal_order 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @nat_bound_of_large_parameter 0 l hy
  have n₁ := @nat_bound_of_large_parameter 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, rooted_direction_relation 0 l c x → c ≤ 60 → rooted_direction_relation 0 (2 * l + 60) 0 x :=
      fun h hc => filtered_model_lift_absorb h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : rooted_direction_relation 0 l 0 l := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have R : rooted_direction_relation 0 l 0 r := L.hei_100 hr
  have m0 : 2 * pow_four_half_size_sub_one 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_four_half_size_sub_one, add_four, pow_succ]
    omega
  have M : rooted_direction_relation 0 l 11 (pow_four_half_size_sub_one 3 l + 1) := (filtered_model_lift_of_le_pow (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * pow_four_half_size_sub_one 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : rooted_direction_relation 0 (2 * l + 60) 0 (polynomial_index 3 l) := filtered_model_lift_absorb (filtered_lift_pow
    ((((n₀ 2).mul (T.mul (L.add (n₀ (polynomial_size_bound_8 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : rooted_direction_relation 0 l 13 (arithmetic_growth_bound 3 (pow_four_half_size_sub_one 3 l)) := (n₀ (4 * 3)).mul M
  have A : rooted_direction_relation 0 l 20 (lifting_degree_bound 3 61 l (pow_four_half_size_sub_one 3 l)) :=
      (P.mul (T.mul (L.hei_100 (Nat.sub_le _ _)))).mono (by decide)
  have C : rooted_direction_relation 0 l 22 (arithmetic_degree_bound_4 61 l (pow_four_half_size_sub_one 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : rooted_direction_relation 0 (2 * l + 60) 20 (theta_table_size 1 3 r 61 l (pow_four_half_size_sub_one 3 l) (polynomial_index 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : pow_four_half_size_sub_one 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (pow_four_half_size_sub_one 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, rooted_direction_relation 0 l c x → c ≤ 60 → rooted_direction_relation 0 (36 * l + 784) 0 x :=
      fun h hc => filtered_model_lift_absorb h (by omega)
  have B := filtered_model_lift_absorb (model_lift_of_degree_bound (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (filtered_model_lift_absorb Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(polynomial_height_le_pow_two (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem polynomial_complexity_exponential_bound (t : ℕ) : trace_congruence_degree_bound t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (exists_bounded_filtered_model_lift rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem auxiliary_complexity_tower_bound (t : ℕ) : trace_congruence_polynomial_degree_bound t ≤ tower_1 2 (2 ^ 16 * (t + 2)) :=
  le_trans (exists_bounded_filtered_model_lift rfl).2 (tower_monotone 2 (by omega))

theorem polynomial_complexity_tower_bound (t : ℕ) : combined_growth_factorial_bound t ≤ tower_1 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := exists_bounded_filtered_model_lift (t := t) rfl
  have E' : rooted_direction_relation 0 (36 * (1488 * (t + 2)) + 784) 0 (trace_congruence_degree_bound t).factorial := filtered_model_lift_absorb
    ((filtered_lift_pow (filtered_model_lift_of_le_pow_1 E le_rfl) E).hei_100 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((nat_bound_of_large_parameter (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (tower_monotone 2 (by omega))

theorem explicit_arithmetic_approximation_bound (slope : AlmostSuperadditiveObservable) (t : ℕ) :
    arithmetic_approximation_bound (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower_1 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (reciprocal_parameter_bound slope t F x h0 h1).trans (add_le_add le_rfl
    (((discriminant_and_growth_bounds _ F).2.1 _ _ (auxiliary_complexity_tower_bound t)).trans ?_))
  exact (discriminant_and_growth_bounds _ F).2.2.2.1 _ _ (polynomial_complexity_exponential_bound t)

theorem vojta_bound_tower_of_almost_superadditive (slope : AlmostSuperadditiveObservable) :
    vojta_bound_condition fun t => tower_1 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (vojta_bound_for_iterated_growth slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (polynomial_complexity_tower_bound t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
