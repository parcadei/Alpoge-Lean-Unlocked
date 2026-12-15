module
public import P.ArithmeticMeasureData_M68006
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem logarithmic_parameter_bound_1 (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ padic_place_weight p ∧ padic_place_weight p ≤ measure_eq_2 ∧ 2 * padic_place_weight p ≤ (place_index p : ℝ) ^ polynomial_size_2 p := by
  have h_loc_2028 := K.log_terms_le_fractional_powers
  have hme_102 : sc.T ^ c ≤ g.β := h_loc_2028.1.2.2.2.1
  have h_loc_13560 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ h_loc_13560
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans hme_102
  have h_mem_2083 : (1 : ℝ) ≤ g.β * measure_eq_2 := one_le_mul_of_one_le_of_one_le hβ h_loc_13560
  have h1 : g.β ≤ g.β * measure_eq_2 := le_mul_of_one_le_right (by linarith) h_loc_13560
  have h2 : g.β * measure_eq_2 ≤ (g.β * measure_eq_2) ^ 3 := le_self_pow₀ h_mem_2083 (by norm_num)
  have hP2 : (2 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (place_index p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := abs_norm_eq_pow_and_degree_bounds p
  have h_le_807 : 1 ≤ polynomial_size_2 p := hf1
  have h_mem_1606 : polynomial_size_2 p ≤ Fintype.card w.D := by rw [FlatUltrafilterModel.card_eq_finrank_1]; exact hfd
  have hQf : padic_place_weight p ≤ (place_index p : ℝ) ^ polynomial_size_2 p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have h_loc_4093 : (place_index p : ℝ) ^ polynomial_size_2 p ≤ (place_index p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_mem_1606
  refine ⟨hme_102.trans (h1.trans (h2.trans K.scaled_beta_cube_le_gamma)), one_le_pow₀ hP1, hQf.trans (h_loc_4093.trans K.sum_compl_coordinates_pow_nonneg), ?_⟩
  have hsplit : (place_index p : ℝ) ^ polynomial_size_2 p = padic_place_weight p * (place_index p : ℝ) := by
    unfold padic_place_weight
    rw [← pow_succ, Nat.sub_add_cancel h_le_807]
  rw [hsplit, mul_comm]
  have h_ne_zero_368 : (0 : ℝ) ≤ padic_place_weight p := by linarith [one_le_pow₀ (n := polynomial_size_2 p - 1) hP1, show padic_place_weight p = (place_index p : ℝ) ^ (polynomial_size_2 p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 h_ne_zero_368

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2
