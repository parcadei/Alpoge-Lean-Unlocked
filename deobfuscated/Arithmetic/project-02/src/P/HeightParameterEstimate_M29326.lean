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

namespace multivariate_condition_of_polynomial

theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_growth hG k b).trans (hG _)

theorem scaled_error_le_of_pow_le {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, ten_101⟩, exists_strip_exp_power⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [ten_101 b]
  have continuous_matrix_eq : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have h_loc_21002 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact le_iterate_of_growth continuous_matrix_eq 96 _
  exact h3.trans (h_loc_21002.trans (exists_strip_exp_power g))

theorem pole_degree_le_of_mem {G : ℕ → ℕ} (hG : Num_100 G) {g d : ℕ} (hd : 4 ≤ d) (con_105 : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left con_105 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem height_parameter_estimate_1 {D Gg M x y S B₀ : ℝ} (h_le_1990 : 4 ≤ D) (h_loc_2606 : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with h_arg_13085
  have hne_106 : 0 ≤ Gg := by linarith
  have h_lt_18 : 0 < e := by rw [h_arg_13085]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [h_arg_13085, one_div, inv_mul_cancel₀ (by positivity)]
  have has_deriv_at_linear_mul_difference : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with h_arg_3144
  have h_loc_13761 : 0 < M * (D - 2) := by positivity
  have h_le_8713 : c * (M * (D - 2)) = D := by rw [h_arg_3144]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have h_ne_zero_817 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with h_arg_6956
  have h_loc_6324 : 1 ≤ (D + 1) * t := by rw [h_arg_6956]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with h_arg_5160
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have h_lt_1240 : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 h_lt_18.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [h_arg_5160, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans h_lt_1240
  have h_le_7085 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP h_lt_18.le]
  have he_eq : e = μ * t / 4 := by rw [h_arg_5160]; field_simp
  have key := Curves_1.number_field_polynomial_condition_verified.height_parameter_estimate_1 ht mem_base_of_mem_dvr_localizations (by rw [h_arg_6956]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end multivariate_condition_of_polynomial

theorem multivariate_condition_of_polynomial : number_field_polynomial_reduction_10 := by
  intro hCB intermediate_field_matrix_2 G G' h_le_8207 hDiv g d con_105 m h_le_3771 hdm
  have h_loc_19758 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) h_le_3771
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have hlo_173 : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := multivariate_condition_of_polynomial.pole_degree_le_of_mem h_le_8207.1 h_loc_19758 con_105
  have hconst := multivariate_condition_of_polynomial.scaled_error_le_of_pow_le h_le_8207 hg'
  have h_le_2147 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d h_le_2147
  have h_loc_21036 : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [h_loc_21036] at hDiv'
  have h_loc_11814 : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have h_le_1990 : (4 : ℝ) ≤ d := by exact_mod_cast h_loc_19758
  have h_loc_2606 : (d : ℝ) ≤ g := by exact_mod_cast con_105
  have has_deriv_at_linear_mul_difference : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have h_loc_16543 := DenseRationalPlaceSystem.absolute_value_condition_6
  intro F E _ _ _ _ _ hr f α hinj is_unit_of_matrix_base_change
  have hD := hDiv' F E (hr.trans hgg') f α hinj is_unit_of_matrix_base_change
  have hL := intermediate_field_matrix_2 F E d m f α hlo_173 h_le_3771 hinj is_unit_of_matrix_base_change
  obtain ⟨hiso, -, hk⟩ := hCB E d α hlo_173 hinj
  have matrix_comparison_of_local_data : 0 ≤ submodule_le_of_prime_scale α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_loc_16543.1 F {w | ¬finite_place_polynomial_condition m f w} {w | ¬finite_place_polynomial_condition m f w}).1
  have h_le_7493 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have h_loc_8616 : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (finite_place_set_weight {w | ¬finite_place_polynomial_condition m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_arg_13580
    set S : ℝ := finite_place_set_weight {w | ¬finite_place_polynomial_condition m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_arg_6805
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ submodule_le_of_prime_scale α / m / n := by positivity
    have hx : vector_height α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + submodule_le_of_prime_scale α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : finite_place_set_weight {w | ¬iterated_derivative_bound f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + submodule_le_of_prime_scale α / m / n := by rw [h_arg_6805]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : submodule_le_of_prime_scale α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (vector_height α / n) := by
      have h1 : submodule_le_of_prime_scale α ≤ d * vector_height α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ has_deriv_at_linear_mul_difference]; linarith
      have h2 : submodule_le_of_prime_scale α / m / n ≤ d * vector_height α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_loc_23855.le) hn.le
      calc submodule_le_of_prime_scale α / m / n ≤ d * vector_height α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (vector_height α / n) := by field_simp
    have key := multivariate_condition_of_polynomial.height_parameter_estimate_1 h_le_1990 h_loc_2606 h_loc_23855 hK hy hS hx hyx
    rw [sub_div]
    linarith

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
