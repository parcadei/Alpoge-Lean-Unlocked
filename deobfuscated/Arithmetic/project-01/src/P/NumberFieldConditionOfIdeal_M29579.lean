import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsResidueSpecialization_M08631
import P.ExistsBoundedIndexSpanningFamily_M07708
set_option autoImplicit false

namespace ProjectiveVarieties_1
open NumberField SmoothHypersurfaces_1

theorem number_field_condition_of_ideal : ReductionAndAtlasHypotheses → bounded_ideal_divisor_and_remainders → exists_bounded_linear_change := by
  intro o matrix_transform_bound_mono_1 N r
  obtain ⟨c₀, h⟩ := matrix_transform_bound_mono_1 r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g padic_field_derivation hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := AlgebraicIntegers.is_term_conditional_prod K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast padic_field_derivation
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos padic_field_derivation)
  obtain ⟨γ, t, t0, t1, a, b⟩ := IntegralIdealMatrices.prime_specialization_of_uniformizer o.height_one_condition_4 g padic_field_derivation (arithmetic_point_condition (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact AlgebraicIntegers.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (AlgebraicIntegers.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end ProjectiveVarieties_1
