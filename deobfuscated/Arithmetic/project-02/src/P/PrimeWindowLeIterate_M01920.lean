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

namespace mv_polynomial_property

theorem prime_window_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G b ≤ G^[99] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 b)

theorem discriminant_bound_le_polynomial_height (f : ℤ[X]) (hdisc : f.discr ≠ 0) : inv_product_pos_and_le_inv_mul_pow f.discr ≤ integer_polynomial_height_1 f := by
  have h_le_8055 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := DenseRationalPlaceSystem.one_le_valuation_cover f.discr
  have h_le_1297 : inv_product_pos_and_le_inv_mul_pow f.discr ≤ |(f.discr : ℝ)| := DenseRationalPlaceSystem.integer_weight_le_abs f.discr hdisc
  have h_loc_7229 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold integer_polynomial_height_1
  apply le_min h_le_1297
  have := Real.one_le_rpow h_loc_7229 parabolic_lie_automorphism_exp_of_nilpotent_ad
  nlinarith

end mv_polynomial_property

theorem mv_polynomial_property : arithmetic_coefficient_bound_4 := by
  intro G G' hL hD g d con_105 f hm exists_weighted_homogeneous_monic_relation hdisc α hα β hβ
  have h1 := (hD g d con_105 f exists_weighted_homogeneous_monic_relation hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have computability_principle_3 := mv_polynomial_property.discriminant_bound_le_polynomial_height f hdisc
  have h_le_8055 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := DenseRationalPlaceSystem.one_le_valuation_cover f.discr
  have hdb : 0 < integer_polynomial_height_1 f := lt_of_lt_of_le (by linarith) computability_principle_3
  have h_le_5658 : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (mv_polynomial_property.prime_window_le_iterate hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_5658 hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * integer_polynomial_height_1 f * integer_polynomial_height_1 f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * integer_polynomial_height_1 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
