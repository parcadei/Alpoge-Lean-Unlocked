import P.DegreeGrowthBound_M10391
import P.SpecializationErrorOfRationalApprox_M13979

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

theorem log_polynomial_growth_le {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have h_loc_9470 : (0 : ℝ) < d := by exact_mod_cast hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_11313 : 0 < L := by linarith
  have h_lt_205 : 0 < L + 1 := by linarith
  have h_loc_8655 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h_le_6383 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_loc_9470
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_loc_15062 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log h_lt_205 h2
    rw [Real.log_mul two_ne_zero h_loc_11313.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos h_loc_9470 h_loc_11313).ne' (pow_ne_zero _ h_lt_205.ne'),
    Real.log_mul h_loc_9470.ne' h_loc_11313.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left h_loc_15062 h_loc_9470.le, mul_le_mul_of_nonneg_right exists_normalized_moment_derivative h_loc_8655]

theorem exists_reduced_fraction_1 (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, co_mul_vec_eq_map_of_real_mul_vec, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have h_ne_zero_1007 : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', h_ne_zero_1007, ?_, Int.isCoprime_iff_gcd_eq_one.mpr co_mul_vec_eq_map_of_real_mul_vec, ?_⟩
  · nlinarith
  · have h_loc_23712 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast h_ne_zero_1007.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem rpow_le_of_log_mul_le {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem rpow_lt_of_log_mul_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem approximation_bound_of_higher_degree {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h_loc_10644 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (coefficientNorm_1 f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d) < |α - x /
            y|) :
    effective_ridout_bound_2 d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy exh_100
  have prime_measure_eq_2 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y ≠ 0 :=
      PolynomialSubstitution_21.homogenized_eval_ne_zero hfd hd hirr x y hy.ne'
  have coefficient_norm_4 : 1 ≤ coefficientNorm_1 f := by
    rw [← PolynomialSubstitution_21.norm_homogenize d f]
    apply PolynomialSubstitution_21.one_le_torsion_complexity
    intro h
    apply hF0
    rw [h]
    simp [exists_partial_specialization_lift]
  have h_loc_8655 : 0 ≤ Real.log (coefficientNorm_1 f) := Real.log_nonneg coefficient_norm_4
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set NondegenerateAdjointRepresentation := 1 + Real.log (coefficientNorm_1 f) with h_le_3234
  have h_le_3978 : 1 ≤ NondegenerateAdjointRepresentation := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have pol_110 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have h_loc_6344 : e * T = 1 := by
    rw [he]
    field_simp
  have intermediate_field_matrix_2 : 0 ≤ C * NondegenerateAdjointRepresentation := mul_nonneg hC (by linarith)
  have h_loc_15676 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * NondegenerateAdjointRepresentation ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) intermediate_field_matrix_2]
  have h_loc_17223 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * NondegenerateAdjointRepresentation ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left h_loc_15676 he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * NondegenerateAdjointRepresentation
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * NondegenerateAdjointRepresentation) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * NondegenerateAdjointRepresentation) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * NondegenerateAdjointRepresentation * (e * T) by ring, h_loc_6344, mul_one]
      _ ≤ e * Real.log y := this
  have h_loc_7344 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have h_loc_13761 : 0 < (d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm_1 f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm_1 f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have h_loc_23058 : Real.log ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d) ≤ 2 * d * NondegenerateAdjointRepresentation :=
    log_polynomial_growth_le (by omega) coefficient_norm_4
  obtain ⟨x', y', h_ne_zero_1007, h_arg_12735, co_mul_vec_eq_map_of_real_mul_vec, heq⟩ := exists_reduced_fraction_1 x hy
  have h_loc_3540 : (0 : ℝ) < y' := by exact_mod_cast h_ne_zero_1007
  have h_loc_6787 : (1 : ℝ) ≤ y' := by exact_mod_cast h_ne_zero_1007
  have h_le_8391 : Real.log y' ≤ Real.log y := Real.log_le_log h_loc_3540 (by exact_mod_cast h_arg_12735)
  have h_le_834 : 0 ≤ Real.log y' := Real.log_nonneg h_loc_6787
  rw [heq] at h1 ⊢
  by_cases h_mem_2233 : 3 ≤ d ∧ C * NondegenerateAdjointRepresentation ≤ Real.log y'
  · have hR := h_loc_10644 h_mem_2233.1 f hfd hirr α hα x' y' h_ne_zero_1007 co_mul_vec_eq_map_of_real_mul_vec h1 h_mem_2233.2
    refine lt_of_le_of_lt ?_ hR
    have h_lt_849 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d) := by
      positivity
    apply rpow_le_of_log_mul_le prime_measure_eq_2 h_lt_849
    rw [Real.log_div (Real.rpow_pos_of_pos h_loc_3540 _).ne' h_loc_13761.ne', Real.log_rpow h_loc_3540]
    have h_loc_5274 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h_loc_5274]
    have hK' : Real.log ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ NondegenerateAdjointRepresentation)]
    linarith [mul_le_mul_of_nonneg_left h_le_8391 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := algebraic_approximation_lower_bound hfd hd hirr hα h_ne_zero_1007 h1
    refine lt_of_lt_of_le ?_ hL
    have h_lt_849 : 0 < 1 / ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply rpow_lt_of_log_mul_lt prime_measure_eq_2 h_lt_849
    rw [one_div, Real.log_inv, Real.log_mul h_loc_13761.ne' (pow_pos h_loc_3540 d).ne', Real.log_pow]
    by_cases hlo_173 : 3 ≤ d
    · have hlt : Real.log y' < C * NondegenerateAdjointRepresentation := by
        by_contra hc
        exact h_mem_2233 ⟨hlo_173, not_lt.mp hc⟩
      have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * NondegenerateAdjointRepresentation) := mul_lt_mul_of_pos_left hlt has_matrix_derivative_at_ratio
      have hB : (d : ℝ) * (C * NondegenerateAdjointRepresentation) + 2 * d * NondegenerateAdjointRepresentation ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have h_lt_382 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left pol_110 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) intermediate_field_matrix_2,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ NondegenerateAdjointRepresentation)]
      have h_le_5529 : 0 ≤ e * Real.log y := mul_nonneg he0.le h_loc_7344
      linarith
    · have has_deriv_at_linear_mul_difference : d = 2 := by omega
      subst has_deriv_at_linear_mul_difference
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at h_loc_17223 h_loc_23058 hA ⊢
      linarith

theorem irreducible_map_int_cast {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : admissible_polynomial_bound adm C)
    {d t : ℕ} (hK : adm (degree_growth_bound_3 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) : ℝ) * (1 + Real.log (coefficientNorm_1 f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d) < |α - x / y|
        := by
  have prime_measure_eq_2 : (0 : ℝ) < y := by exact_mod_cast hy
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hlo_173 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_4261 : 1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold unary_polynomial_degree_bound; push_cast; ring]
  have h_loc_6692 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_loc_16213 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have residue_matrix_finset_property : 1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [h_loc_4261]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [h_loc_4261]
    field_simp
    ring
  have hn : 2 ≤ degree_growth_bound_3 d t := by
    unfold degree_growth_bound_3
    omega
  have hF0 : exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y ≠ 0 :=
      PolynomialSubstitution_21.homogenized_eval_ne_zero hfd (by omega) hirr x y
      hy.ne'
  have coefficient_norm_4 : 1 ≤ coefficientNorm_1 f := by
    rw [← PolynomialSubstitution_21.norm_homogenize d f]
    apply PolynomialSubstitution_21.one_le_torsion_complexity
    intro h
    apply hF0
    rw [h]
    simp [exists_partial_specialization_lift]
  have hM : (y : ℝ) ≤ adic_lifting_index x y := by
    unfold adic_lifting_index
    rw [abs_of_pos prime_measure_eq_2]
    exact le_max_right _ _
  have hMp : 0 < adic_lifting_index x y := lt_of_lt_of_le prime_measure_eq_2 hM
  have h_exists_120 : (C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) : ℝ) * (1 + Real.log (CompatibleTorsionAction (PolynomialSubstitution_21.homogenize_integer_polynomial_1
      d f))) ≤
      Real.log (adic_lifting_index x y) := by
    rw [PolynomialSubstitution_21.norm_homogenize]
    exact hY.trans (Real.log_le_log prime_measure_eq_2 hM)
  have hei_109 := hC (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) hn hd _ hK residue_matrix_finset_property (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f)
    ⟨PolynomialSubstitution_21.homogenize_int_is_homogeneous hfd.le,
        PolynomialSubstitution_21.squarefree_map_homogenize_int hfd hirr⟩ x y hxy hF0 h_exists_120
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((unary_polynomial_degree_bound t : ℕ) : ℝ) + 1) with h_loc_18443
  have h_loc_1940 : 0 ≤ E := by
    rw [h_loc_18443]
    linarith
  have h_loc_15404 : (0 : ℝ) < |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have coordinate_polynomial_5 : adic_lifting_index x y ^ E < |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log h_loc_15404]
    apply Real.exp_lt_exp.mpr
    linarith [hei_109]
  have definable_irreducible_chart_criterion : (y : ℝ) ^ E < |((exists_partial_specialization_lift (PolynomialSubstitution_21.homogenize_integer_polynomial_1 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow prime_measure_eq_2.le hM h_loc_1940) coordinate_polynomial_5
  have height_linear_forms_le := specialization_error_of_rational_approx hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add prime_measure_eq_2, ← hsum, h_loc_18443]
    congr 1
    ring
  have h_loc_9470 : (0 : ℝ) < d := by linarith
  have h_loc_13761 : 0 < (d : ℝ) * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm_1 f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm_1 f := by linarith
    positivity
  rw [div_lt_iff₀ h_loc_13761]
  have h_loc_3471 : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * coefficientNorm_1 f * (coefficientNorm_1 f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le definable_irreducible_chart_criterion height_linear_forms_le
  have := lt_of_mul_lt_mul_left h_loc_3471 (pow_nonneg prime_measure_eq_2.le d)
  linarith


theorem degree_growth_approximation_bound {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : degree_growth_condition_with_real_parameter (degree_growth_bound_3 d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold degree_growth_condition_with_real_parameter
  have pol_110 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have adj_101 : (t : ℝ) + 1 ≠ 0 := by linarith
  have prime_bound_le : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_loc_2128 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at prime_bound_le h_loc_2128 ⊢
  have h_loc_8506 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have tan_101 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_le_8669 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_loc_10886 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_loc_10886, le_div_iff₀ (by positivity)]
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have intertwine_transformed_operator : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_loc_23855 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have projection_intertwines_matrix : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ tan_101 parabolic_lie_automorphism_exp_of_nilpotent_ad _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_loc_23855]; linarith)
      _ ≤ 1 / 2 := intertwine_transformed_operator
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : degree_growth_bound_3 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold degree_growth_bound_3
    ring
  have hpn : (1 - x) ^ degree_growth_bound_3 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ degree_growth_bound_3 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one tan_101 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg tan_101 _) projection_intertwines_matrix _
  have exists_normalized_moment_derivative : (d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * (1 - x) ^ degree_growth_bound_3 d t)
      = ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * ((d : ℝ) * (1 - x) ^ degree_growth_bound_3 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t * 1 := mul_le_mul_of_nonneg_left exists_normalized_moment_derivative (by positivity)
    _ = ((2 + δ) ^ 2) ^ degree_growth_bound_3 d t := mul_one _

theorem polynomial_elimination_condition_holds_11 : binary_bound_of_ridout_spec := by
  intro C hC d t hd
  have h := approximation_bound_of_higher_degree (t := t) hd (C := (C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun hlo_173 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      irreducible_map_int_cast (adm := degree_growth_condition_with_real_parameter) hC (degree_growth_approximation_bound (by omega) t) hlo_173 hfd hirr hα hy hxy h1 hY)
  unfold scaled_degree_growth_bound
  push_cast
  exact h

end ExplicitBounds_1.PolynomialGrowthBounds
