import P.GeneratedSublatticeOfWeightParity_M54562
import P.EventuallyPrimeFinsetCondition_M01621
import P.PolynomialCostLeIterate_M63701
import P.EventuallyPrimeBound_M62650
import P.RankMapEvalEq_M72865
import P.HypersurfaceStabilizerCondition_M88585
import P.OneLeHeight_M51952
import P.LogarithmicRadiusEstimate_M02258
import P.ExistsThetaMemMulWithSmulIdentity_M93352
import P.ExistsBoundedIndexSpanningFamily_M22145
import P.Tower_M97999
import P.UnimodularTupleEstimate_M58553
import P.OneLeHeight_M17863

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
open Ari_102
open MetricCone Had_100
namespace SubspaceDegree
open Ari_102.SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)
theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_affine_enlargement {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (recursive_weight_bound :
    d.degree_and_prime_error_bounds C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.pair_weight_bound_with_prime_errors C := by
  intro k E p hp
  exact ⟨DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin (PrimeMatrixEstimates.eventually_ne_zero_mod_prime ℚ hp),
      PrimeMatrixEstimates.exists_prime_weight_error d E h₀ recursive_weight_bound hC hp⟩


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_estimate_of_composite_threshold {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.pair_weight_bound_with_prime_errors C :=
  ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_affine_enlargement d (h₀ := by norm_num)
      (recursive_weight_bound := ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_bound_of_large_constant d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_additive_enlargement {C₀ C : ℝ} (hC₀ :
    d.degree_and_prime_error_bounds C₀)
    (hC : C₀ + 96 ≤ C) : d.prime_measure_condition C := by
  intro k E h₀
  exact ⟨PolynomialMatrixMethods.hypersurface_stabilizer_condition E, PolynomialMatrixMethods.hypersurface_stabilizer_nonneg E, PolynomialMatrixMethods.quadratic_logarithmic_valuation_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PolynomialMatrixMethods.projection_coloring_sum_estimate d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_estimate_of_sum_threshold {C : ℝ} (hC : 90 + 96 ≤
    C) : d.prime_measure_condition C :=
  ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_additive_enlargement d (hC₀ :=
      ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_bound_of_large_constant d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.rational_matrix_weight_of_bounded_filtration {C₁ C₂ C₃ C : ℝ} (star :
    d.prime_measure_hypothesis_1 C₁)
    (hC₁ : 0 ≤ C₁) (recursive_weight_bound : d.prime_measure_condition_1 C₂) (hC₂ : 0 ≤ C₂) (h_loc_13037 : 0 ≤ C₃)
    (h_loc_12558 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R → 1 ≤ |x| →
      d.rational_matrix_weight_1 (DenseRationalPlaceSystem.odd_block_subobject z R) (rational_row_matrix x R) ≤ z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.prime_measure_condition_10 C := by
  intro a b c E R₀ R₁ ν ha hab add eventually_distance_bound_of_rationality hR₀ hR₁
    fin range exists_complementary_rank_minor off
  have h : IntegralMatrices.CoprimeSumHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, add, eventually_distance_bound_of_rationality, hR₀, hR₁, fin, range, exists_complementary_rank_minor, off⟩
  have arithmetic_compatibility_of_three_comparisons := h.arithmetic_compatibility_of_three_comparisons
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower_1 := h_loc_12558 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower_1
  have above := h.exists_field_extension_of_integral d star
  have below := h.rank_preserving_evaluation_bound d tower_1
  have sections := recursive_weight_bound h.prime_power_modulus_comparison ν (2 * E.arithmetic_compatibility_of_three_comparisons) (by rw [h.valuation_bound_eq_triple]; omega)
  simp only [IntegralMatrices.CoprimeSumHypotheses.prime_power_modulus_comparison, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.local_divisor_weight_1 ν (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) at sections
  have m₁ := IntegralMatrices.log_bound_of_le_sq (m := 2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁) (n := E.arithmetic_compatibility_of_three_comparisons) (by omega) (by nlinarith)
  have m₂ := IntegralMatrices.log_bound_of_le_sq (m := 4 * R₀ + 3) (n := E.arithmetic_compatibility_of_three_comparisons) (by omega) (by nlinarith)
  have m₃ := IntegralMatrices.log_bound_of_le_sq (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁)) (n := E.arithmetic_compatibility_of_three_comparisons)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (by omega : R₀ ≤ E.arithmetic_compatibility_of_three_comparisons)
  have n₁ : (R₁ : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (by omega : R₁ ≤ E.arithmetic_compatibility_of_three_comparisons)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.arithmetic_compatibility_of_three_comparisons : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have mem_of_coordinate_extension : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := reciprocal_integral_bound_nonneg (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left mem_of_coordinate_extension hC₁
  have e₆ := mul_le_mul_of_nonneg_left mem_of_coordinate_extension hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.global_estimate_of_combined_threshold {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.prime_measure_condition_10 C :=
  ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.rational_matrix_weight_of_bounded_filtration d (star :=
      ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_two_hundred_le d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (recursive_weight_bound := ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_of_ninety_le d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (h_loc_13037 := by norm_num)
    (h_loc_12558 := fun _ _ _ hfin hz hx => PrimeMatrixFamilies.exists_logarithmic_error_bound d hfin hz hx) hC

end SubspaceDegree
end ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
