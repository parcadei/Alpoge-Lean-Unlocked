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

lemma succ_pow_self_le (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ mem_of_coordinate_extension d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold mem_of_coordinate_extension
  exact_mod_cast h2

theorem mv_polynomial_identity_2 : homogeneous_polynomial_condition_1 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_loc_5588
  have h_loc_3522 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_loc_5588.symm
  have hpd : p.natDegree ≤ d := by
    have := polynomial_condition_of_integral_corrections.nat_degree_aeval_homogenize_le p d
    rwa [h_loc_3522, ← h_loc_5588] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_loc_3522
    rw [← h_loc_3522, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := polynomial_condition_of_integral_corrections.exists_bounded_shift_coeff_ne_zero hp0 hpd
  have hfc : (polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [polynomial_condition_of_integral_corrections.coeff_shifted_polynomial_eq_sum]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (polynomial_condition_of_integral_corrections.nat_degree_shifted_polynomial_le p d t) hfc
  have eq_zero_of_rat_mul_integral : polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_loc_13016 : Squarefree ((polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [polynomial_condition_of_integral_corrections.map_shifted_polynomial_rat]
    refine polynomial_condition_of_integral_corrections.squarefree_shifted_polynomial (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← polynomial_condition_of_integral_corrections.map_shifted_polynomial_rat,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_loc_3522]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_loc_3522, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have h_lt_325 : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ mem_of_coordinate_extension d * L :=
    mul_le_mul_of_nonneg_right (succ_pow_self_le d) h_lt_325
  refine ⟨polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d t, t, htd, eq_zero_of_rat_mul_integral, hfd,
    polynomial_condition_of_integral_corrections.discr_ne_zero_of_squarefree_map_rat h_loc_13016, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).support.eq_empty_or_nonempty with he | eva_108
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) h_lt_325
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ eva_108
        (fun i => ((polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact polynomial_condition_of_integral_corrections.transformed_coeff_mem p d t htd L hLp k
  · intro x y
    rw [polynomial_condition_of_integral_corrections.homogenize_shifted_polynomial, polynomial_condition_of_integral_corrections.eval_shifted_homogenize hpd, h_loc_3522]

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
