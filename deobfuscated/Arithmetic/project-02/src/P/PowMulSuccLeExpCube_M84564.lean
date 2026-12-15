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

namespace number_field_polynomial_interpolation_holds

lemma pow_mul_succ_le_exp_cube {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_le_7551⟩, exists_strip_exp_power⟩ := hL
  have homogeneous_component_eq_self_1 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (h_le_7551 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => le_trans (by simp) (homogeneous_component_eq_self_1 b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (h_le_7551 b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := homogeneous_component_eq_self_1 g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := exists_strip_exp_power g

lemma exp_nat_le_three_pow (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma one_le_integer_height (m : ℤ) : 1 ≤ inv_product_pos_and_le_inv_mul_pow m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end number_field_polynomial_interpolation_holds

theorem number_field_polynomial_interpolation_holds : number_field_polynomial_interpolation := by
  intro G G' hL hP g d con_105 f N q hd hD hN hq hw map_zeta_ratio_inv_action coordinate_height_bound_one determinant_product_equations_of_fintype hz2
  have height_ratio_le := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have h_le_5723 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := DenseRationalPlaceSystem.polynomial_abs_value_property.bound finite_polynomial_statement absolute_value_condition_6 ε'
    (G (g + 1) : ℝ) hε0 f N q (fun jet_eval α => height_ratio_le ℚ E (by simp) jet_eval α) hD hN hq (hw E) hs
    map_zeta_ratio_inv_action determinant_product_equations_of_fintype coordinate_height_bound_one hz2
  refine hb.trans ?_
  have h_loc_1568 := number_field_polynomial_interpolation_holds.one_le_integer_height (f.leadingCoeff * f.discr)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (number_field_polynomial_interpolation_holds.exp_nat_le_three_pow _).trans ?_
    exact_mod_cast number_field_polynomial_interpolation_holds.pow_mul_succ_le_exp_cube hL g
  have ten_101 : inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      inv_product_pos_and_le_inv_mul_pow (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le h_loc_1568 (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad ten_101 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
