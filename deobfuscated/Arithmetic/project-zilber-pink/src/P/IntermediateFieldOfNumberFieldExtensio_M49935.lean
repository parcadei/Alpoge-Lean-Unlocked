import P.SeparatingCoordinatesMono_M04725
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)
section gen
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K}
end gen
section h_arg_10288
variable {l : ℕ} [Fact l.Prime]
end h_arg_10288
section weighted_monomial_mem
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end weighted_monomial_mem
section h_arg_5786
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_5786
section h_arg_1045
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_1045
section h_arg_6448
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)
end h_arg_6448
theorem intermediate_field_of_number_field_extension [PolynomialMethods.T.Sc] (hG : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) : finite_scale_index.finitary_prime_condition.T.tagged_matrix_inverse_separation_condition := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * prime_weight_condition_4 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : prime_weight_level_condition L l β prime_weight_condition_4 c := h_le_7729 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow β
  have e1 : (l : ℝ) ^ (4 * a + (2 * prime_weight_condition_4 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * prime_weight_condition_4 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := separating_coordinates_conjugate_bound d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact separating_coordinates_mono_1 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', arithmetic_function_family_mono_1 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact arithmetic_function_family_mono_1 (arithmetic_family_of_inverse_action d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end finite_scale_index.finitary_prime_condition
