import P.InseparableResidueComparison_M45289
import P.ExistsResidueSpecialization_M08631
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 AlgebraicIntegers

theorem intermediate_field_relation_hypothesis.exists_exponential_counting_parameters {r : ℕ} {d : ℝ} (r1 : 1 ≤ r) (d1 : 1 ≤ d) : (4 * d) ^ r ≤ norm_sq_mul_pow_le_sum_of_squares 2 r d ∧ 4 * d ≤ norm_sq_mul_pow_le_sum_of_squares 2 r d ∧ r * (4 * 2 ^ r * d) ^ r ≤ norm_sq_mul_pow_le_sum_of_squares 2 r d := by
  have deformed_anticommutator : 2 ≤ 2 * d := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have a : 4 * d ≤ (2 * d) ^ 2 := by nlinarith
  have b : 2 ^ r ≤ (2 * d) ^ r := pow_le_pow_left₀ zero_le_two deformed_anticommutator r
  have c : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have e : 4 * 2 ^ r * d ≤ (2 * d) ^ (2 + r) := by
    rw [pow_add, mul_right_comm]
    exact mul_le_mul a b (by positivity) (by positivity)
  refine ⟨(pow_le_pow_left₀ (by positivity) a r).trans ?_, a.trans (pow_le_pow_right₀ x1 (by nlinarith)),
    (mul_le_mul (c.trans b) (pow_le_pow_left₀ (by positivity) e r) (by positivity) (by positivity)).trans ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ x1 (by nlinarith)
  · rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x1 (by nlinarith)

theorem number_field_ideal_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1 := by
  refine fun _ _ => ⟨2, fun K _ _ D padic_field_derivation => ?_⟩
  obtain ⟨h1, h2, h3⟩ := intermediate_field_relation_hypothesis.exists_exponential_counting_parameters (finrank_pos (R := ℚ) (M := K)) (is_term_conditional_prod K)
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I padic_field_derivation hI
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)))⟩, g⟩
  · obtain ⟨z, h⟩ := exists_residue_specialization K padic_field_derivation y
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D))⟩

end ProjectiveVarieties_1.E
