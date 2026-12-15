import P.BoundOfDisjointPrimeSupports_M05467
import P.ArithmeticPolynomialPrinciple_M18308
import P.NumberFieldPolynomialConditionHolds_M47933
import P.LogHeightIntLeOfAbsLe_M59062
import P.NumberFieldPolynomialConditionOfLift_M26454
import P.CoeffNormSumRename_M81183
import P.EffectiveFormBoundMono_M08154
import P.StableLiftIterateMono_M10893
import P.ProjectivePointConditionMono_M87741

namespace w_arith.NatBounds.NaturalNumber
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.NatBounds.CommonModulusApproximation_1

theorem degree_height_bound_mono_2 {e e' : ℕ → ℕ} (h : degree_height_bound_condition e e) (le : ∀ g, e g ≤ e' g) : degree_height_bound_condition e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem arithmetic_dimension_le_iterate {K : ℕ → ℕ} (h : Num_100 K) (g : ℕ) : V.number_field_polynomial_2.arithmetic_dimension_bound g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.mat_101 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.third_iterate_lower_bound g))
    (by omega)) (h.pow_le_span_bounded_monomials (h.lev_100 (h.le_iterate_of_growth 2 g) (parameter_expression_le_pow h (by omega) le_rfl))
      (parameter_expression_le_pow h (by omega) (by omega)))
  h.up (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation a))))) (by omega)

theorem explicit_genus_bound {K : ℕ → ℕ} (h : Num_100 K) : Moc_101.log_height_discriminant_estimate K^[99 ^ 2] :=
  Moc_101.arithmetic_polynomial_condition_holds_8 _ _ (h.lift_iterate_of_prime_power_window 1 fun _ => le_rfl) (effective_faltings_coset_bound_holds _ _ (h.lift_iterate_of_prime_power_window 0 fun _ => le_rfl))
    (degree_height_bound_mono_2 V.number_field_polynomial_2.arithmetic_polynomial_principle.1 (arithmetic_dimension_le_iterate h))

theorem pow_dvd_of_mem_sup_span {K : ℕ → ℕ} (h : Num_100 K) : nat_function_growth_condition_1 (jump_1 K) :=
  Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.field_computability_of_mono Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.degree_bound_condition_mono V.ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11 _ _
    (h.lift_iterate_of_prime_power_window 2 fun b => h.iterate_pow_le_jump (by norm_num) b) (explicit_genus_bound h)
    (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift_2 _ _ (h.lift_iterate_of_prime_power_window 1 fun _ => le_rfl))
    (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_holds_1 _ _ (h.lift_iterate_of_prime_power_window 1 fun _ => le_rfl))

end w_arith.NatBounds.NaturalNumber
