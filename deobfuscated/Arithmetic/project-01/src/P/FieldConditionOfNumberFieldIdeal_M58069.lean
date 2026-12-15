import P.InseparableResidueComparison_M45289
import P.ExistsResidueSpecialization_M08631
import P.ExistsBoundedIndexSpanningFamily_M07708
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

theorem field_condition_of_number_field_ideal : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1 → ideal_factorization_condition := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.primitive_recursive id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g padic_field_derivation hg => ?_⟩
  have d := AlgebraicIntegers.is_term_conditional_prod K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast padic_field_derivation
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos padic_field_derivation)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ norm_sq_mul_pow_le_sum_of_squares c r x := (zero_le_one.trans d).trans (e.log_exp_condition c 0 r 0 0 x 0 r1 d).1
  have exists_continuous_polynomial_divided_difference := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := IntegralIdealMatrices.prime_specialization_of_uniformizer o.height_one_condition_4 g padic_field_derivation (arithmetic_point_condition ((D ^ 2 : ℕ) * norm_sq_mul_pow_le_sum_of_squares c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.log_exp_condition c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.log_exp_condition (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.log_exp_condition 0 0 r 0 2 (D * x) 0 r1 exists_continuous_polynomial_divided_difference
  have shifted_commutator_sandwich_eq_zero : (D : ℝ) ^ 2 ≤ norm_sq_mul_pow_le_sum_of_squares (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have mul_106 := (e.log_exp_condition c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul shifted_commutator_sandwich_eq_zero mul_106 p ((sq_nonneg _).trans shifted_commutator_sandwich_eq_zero)).trans ((e.log_exp_condition (0 + 2) c r 0 0 (D * x) 0 r1 exists_continuous_polynomial_divided_difference).2.2.2.1.trans
    ((e.log_exp_condition (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 exists_continuous_polynomial_divided_difference).2.2.1 (by omega) le_rfl le_rfl))

end ProjectiveVarieties_1.E
