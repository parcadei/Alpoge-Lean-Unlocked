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

namespace finite_log_bound_holds_1

theorem degree_succ_le_coordinate_bound (d : ℕ) : (d : ℝ) + 1 ≤ mem_of_coordinate_extension d := by
  unfold mem_of_coordinate_extension
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem filtration_mono (d : ℕ) : degree_constant d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold degree_constant
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem scaled_degree_bound (d : ℕ) :
    degree_constant d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ mem_of_coordinate_extension d := by
  have hK := filtration_mono d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold mem_of_coordinate_extension
  calc degree_constant d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end finite_log_bound_holds_1

theorem finite_log_bound_holds_1 : finite_log_bound := by
  intro d f hf hd
  have hs1 := one_le_size_of_ne_zero f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := mahler_measure_le_degree_mul_size f d hd
  have parabolic_automorphism_and_mul_inv : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ mem_of_coordinate_extension d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (finite_log_bound_holds_1.degree_succ_le_coordinate_bound d) hs0)
  refine ⟨?_, fun z hz => (norm_root_le_mahler_measure f hf z hz).trans parabolic_automorphism_and_mul_inv,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := exists_root_family f
    have key := abs_discriminant_le_root_product finite_polynomial_statement f hf α hα
    rw [← mahler_measure_eq_prod_roots f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ degree_constant d := by unfold degree_constant; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ degree_constant d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ degree_constant d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = degree_constant d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ mem_of_coordinate_extension d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (finite_log_bound_holds_1.scaled_degree_bound d) hp
  · rw [← mahler_measure_eq_prod_roots f α hα]
    exact parabolic_automorphism_and_mul_inv
  · refine (abs_eval_homogenize_le f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (finite_log_bound_holds_1.degree_succ_le_coordinate_bound d) hs0) hm

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
