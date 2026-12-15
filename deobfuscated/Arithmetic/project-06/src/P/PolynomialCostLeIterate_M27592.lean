import P.FinitePolynomialHeightEstimate_M71893
import P.LogResidueNormNonneg_M87694
import P.UniformNumberFieldTupleEstimate_M18750
import P.MapAugmentedCoordinates_M72767
import P.CoordinateGrowthCompSevenIndex_M26233
import P.FinrankLeLogDiscr_M77537
import P.LogarithmicRadicalNonneg_M31345
import P.NotDvdOfEvalZero_M37530
import P.IdealEstimateLinearIndependence_M28107
import P.LinearIndependenceHolds_M32013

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
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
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
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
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
    polynomial_height_estimate q (1 / (t + 1)) (polynomial_height_bound_2 (trace_congruence_successor_bound q t)) (theta_fourier_term q t) :=
  matrix_coordinate_complexity_bound (one_le_polynomial_height_bound (Nat.succ_pos _)) (CommonFormallyEtaleHypersurfaceChart.Data_1.polynomial_condition_of_independence ideal_estimate_linear_independence linear_independence_holds)
    _ _ _ _ q t hq (computable_polynomial_degree_estimate q)
    (polynomial_degree_height_estimate slope (Nat.succ_pos _) (le_max_right _ _))

theorem reciprocal_parameter_bound (t : ℕ) : arithmetic_approximation_bound (1 / (t + 1)) (trace_congruence_degree_bound t) (trace_congruence_polynomial_degree_bound t) :=
  abc_of_cubic_estimate (matrix_height_approximation slope le_rfl (t + 1))

theorem vojta_bound_for_iterated_growth : vojta_bound_condition combined_growth_factorial_bound := fun t _ F _ _ _ x h0 h1 =>
  (reciprocal_parameter_bound slope t F x h0 h1).trans (add_le_add le_rfl (polynomial_cost_le_iterate _ _ F))

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
