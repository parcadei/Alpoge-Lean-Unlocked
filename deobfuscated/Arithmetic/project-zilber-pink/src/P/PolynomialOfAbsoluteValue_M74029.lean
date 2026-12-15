import P.ExistsIntermediateFieldWithIndepGenera_M47350
import P.ExistsPositiveTraceRatio_M89270
import P.DeterminantProductEquationsOfFintype_M59801
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
open W (BoundedAlgebraicInteger bounded_complex_family)
open W.IntegralLinearIndependence
variable {g : ℕ} {τ : WittCoordinateLift g} {s : ℂ} {B : ℝ}
theorem polynomial_of_absolute_value (base : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) : polynomial_substitution_condition_7 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  have pm := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model (PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.exists_perm_iff_constant_on_classes g M)
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)), by have := Fintype.card_pos (α := Equiv.Perm (FiniteRelationWitnesses g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono δ
    obtain ⟨t, t2, matrix_submodule_bound_combined⟩ := determinant_product_equations_of_fintype _ hτ
    obtain ⟨i, hi⟩ := exists_evaluation_ne_zero_1 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * number_field_evaluation_estimate M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * number_field_evaluation_estimate M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (matrix_submodule_bound_combined ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, map_zeta_ratio_inv_action, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, com_109, v⟩ := (galois_level_compatibility_refl coefficient_norm_estimate nondegenerate_matrix_conditions_hold δ hτ (eliminant_invariant_of_congruent coefficient_norm_estimate (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero com_109, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := CompatibleRealComplexCoordinates.exists_mul_vec_eq_add_of_congruent h (CompatibleRealComplexCoordinates.pre_100 c)
    have := v M _ (by positivity) dvd_rfl (CompatibleRealComplexCoordinates.pre_100 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      CompatibleRealComplexCoordinates.rational_intertwiner_translate _ _ _ hM, ← CompatibleRealComplexCoordinates.theta_value_eq_scaled_eval, ← CompatibleRealComplexCoordinates.theta_value_eq_scaled_eval, weighted_degree_sequence_condition.map_aeval_eq_zero_of_ker_le, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), quadratic_exp_invariant_int_shift, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ com_109]
end finite_scale_index.polynomial_differentiation_condition_1.T
