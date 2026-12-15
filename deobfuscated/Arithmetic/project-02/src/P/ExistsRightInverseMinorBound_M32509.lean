import P.OneLeValuationCover_M96812
import P.ExistsUniformTraceBound_M72284
import P.PolynomialConditionOfIntegralCorrectio_M05004
import P.ExistsPermIffConstantOnClasses_M39343
import P.MvPolynomialOfUnivariate_M91406
import P.PolynomialAbsValueProperty_M57699
import P.ExistsRescaledParameterBounds_M23900
import P.NumberFieldPolynomialAbsoluteValueBoun_M38194
import P.CompareLocalMeasureProfiles_M62615
import P.ExistsSplittingGenerator_M72437
import P.DedekindCoefficientBound_M24831
import P.AbsoluteValueNormalizationHolds_M63822
import P.NumberFieldAbsBound_M95483
import P.FinitePolynomialStatement_M53667
import P.AbsoluteValueCondition_M11845
import P.AbsoluteValueBoundHolds_M60484
import P.GaloisPrimeSetEstimate_M05000
import P.NumberFieldAbsoluteEstimate_M93785
import P.ValuationMonicRootLeOne_M81782
import P.HeightParameterEstimate_M46211
import P.AbsEvalLeOfCoeffBound_M95111
import P.GaloisExtensionProperty_M79074
import P.MemOfCoordinateExtension_M91594

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module Polynomial w_arith.V.EffectiveForm_1
open DenseRationalPlaceSystem

namespace multivariate_property_of_polynomial

lemma scaled_span_pow_mul_mem {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, h_le_7551⟩, exists_strip_exp_power⟩ := hL
  have ten_101 : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have local_valuation_transfer_of_variable_family : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (ten_101 x) (h_le_7551 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => local_valuation_transfer_of_variable_family x) (by norm_num : 2 ≤ 99) g
  have h_le_5658 : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := local_valuation_transfer_of_variable_family g
  have hB := h_le_7551 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (h_le_5658 ▸ h2.trans (exists_strip_exp_power g)), le_trans one (h_le_5658 ▸ h2.trans (exists_strip_exp_power g))⟩

lemma mono (hS : SearchEncodingBounds) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (h_loc_20404 : B ≤ B')
    (h : ‖α - β‖ ≤ B * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * inv_product_pos_and_le_inv_mul_pow f.leadingCoeff *
        min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) *
          inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * inv_product_pos_and_le_inv_mul_pow f.leadingCoeff *
        min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) *
          inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have h_le_1793 : 0 ≤ inv_product_pos_and_le_inv_mul_pow f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have h_loc_7313 : 0 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ integer_polynomial_height_1 f :=
    le_min (abs_nonneg _) (mul_nonneg h_loc_7313 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg h_loc_7313 (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma exi_138 (hS : SearchEncodingBounds) (hL : nonarchimedean_discriminant_bounds) {d : ℕ} (hd : 3 ≤ d)
    {ε Int_101 : ℝ} (hε : 0 < ε) (h_le_7215 : 0 ≤ Int_101) (hBc : degree_approximation_bound d ε Int_101) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ Int_101 * d * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ Int_101 * d * inv_product_pos_and_le_inv_mul_pow f.leadingCoeff *
        min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * √|(f.discr : ℝ)|) *
          inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have h_ne_zero_861 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast DenseRationalPlaceSystem.absolute_value_sum_bound_holds.count_fiber_sum_pos _ _
  have h_loc_4302 : (0 : ℝ) < (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast DenseRationalPlaceSystem.absolute_value_sum_bound_holds.count_fiber_sum_pos _ _
  have h_lt_84 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_ne_zero_861)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.count_fiber_sum_pos _ _).ne')))
    (fun K _ _ γ w hγ =>
      DenseRationalPlaceSystem.absolute_value_sum_bound_holds.normalized_discriminant_bound_of_ne_zero w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_ne_zero_861)))
    (fun K _ _ γ w hγ =>
      DenseRationalPlaceSystem.absolute_value_sum_bound_holds.normalized_discriminant_bound w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have add_le_mul_add_div := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast h_ne_zero_861)
        (by exact_mod_cast (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.count_fiber_sum_pos _ _).ne')))
    (fun K _ _ γ w hγ =>
      DenseRationalPlaceSystem.absolute_value_sum_bound_holds.degree_mul_discriminant_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) := (hS1 _).1
  have h_loc_23339 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε) =
      inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) * inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have h_le_3574 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := DenseRationalPlaceSystem.absolute_value_sum_bound_holds.combined_cover_eq_max h_ne_zero_861 hD
  have h_loc_13804 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) =
      inv_product_pos_and_le_inv_mul_pow f.discr * DenseRationalPlaceSystem.absolute_value_sum_bound_holds.weighted_sum_on_count_fibre f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact DenseRationalPlaceSystem.absolute_value_sum_bound_holds.combined_cover_eq_max hD h_ne_zero_861
  have h_loc_14013 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ≤ inv_product_pos_and_le_inv_mul_pow f.leadingCoeff * inv_product_pos_and_le_inv_mul_pow f.discr :=
    (hS1 _).2.2 _
  have h_le_5480 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := (hS1 _).1
  have h_le_3472 : inv_product_pos_and_le_inv_mul_pow f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_ne_zero_861
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [h_loc_23339] at r1 r2 add_le_mul_add_div
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 add_le_mul_add_div
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at add_le_mul_add_div
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have evr_100 := DenseRationalPlaceSystem.absolute_value_sum_bound_holds.product_bound_of_factorization_1 h_le_7215 h_le_3574 (by linarith) (by positivity) hP1 exists_normalized_moment_derivative h_loc_13804 r1
  have blm_100 := DenseRationalPlaceSystem.absolute_value_sum_bound_holds.product_bound_of_nonneg h_le_7215 h_le_3574 (Real.sqrt_nonneg _) h_lt_84 exists_normalized_moment_derivative h_loc_14013
    (by linarith) r2
  obtain ⟨def_100, par_102⟩ := DenseRationalPlaceSystem.absolute_value_sum_bound_holds.product_bound_of_factorization h_le_7215 h_le_3574 (abs_nonneg _) h_lt_84 h_loc_4302
    (by linarith) h_le_3472 hRA add_le_mul_add_div
  unfold integer_polynomial_height_1
  rw [hfd]
  exact ⟨DenseRationalPlaceSystem.absolute_value_sum_bound_holds.le_mul_min_mul par_102 evr_100, DenseRationalPlaceSystem.absolute_value_sum_bound_holds.le_mul_min_mul def_100 blm_100⟩

end multivariate_property_of_polynomial

theorem multivariate_property_of_polynomial : number_field_polynomial_generation := by
  intro G G' h_le_8207 hW g d con_105
  show root_distance_height_discriminant_bounds d (1 / ((g : ℝ) + 1)) (G' g)
  have h_loc_19178 := finite_polynomial_statement
  have hS := search_bounds_of_local_conditions h_loc_19178
  have residue_constant_3 := number_field_abs_bound_3 h_loc_19178
  obtain ⟨h_le_2615, continuous_matrix_eq⟩ := multivariate_property_of_polynomial.scaled_span_pow_mul_mem h_le_8207 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : degree_approximation_bound d (1 / ((g : ℝ) + 1)) (G g) := hW g d con_105
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases has_deriv_at_linear_mul_difference : d = 2
    · subst has_deriv_at_linear_mul_difference
      exact multivariate_property_of_polynomial.mono hS (by exact_mod_cast continuous_matrix_eq)
        (DenseRationalPlaceSystem.absolute_value_sum_bound_holds.exists_rescaled_parameter_bounds h_loc_19178 hS hfd hD hα hβ _ hε)
    · refine multivariate_property_of_polynomial.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [DenseRationalPlaceSystem.absolute_value_sum_bound_holds.small_linear_combination_indices (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_le_2615
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast con_105
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact multivariate_property_of_polynomial.mono hS hle
      (multivariate_property_of_polynomial.exi_138 hS residue_constant_3 hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
