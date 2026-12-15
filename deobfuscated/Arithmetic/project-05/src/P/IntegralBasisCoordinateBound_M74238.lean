import P.ExistsPosNatNormNeOneAndLogEq_M46351
import P.WeightedMonomialSystemBound_M62001
import P.MatrixFamilyBoundValid_M30736
import P.IntegralNumberFieldCondition_M90837

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open denominator_number_field_valuation_condition

theorem integral_basis_coordinate_bound {n : ℕ} {K : faltings_data} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ)) (E b : ℕ) :
    (∀ x ∈ explicit_constant_family T E δ b, ∃ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
      CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
      (Bounded_1 (b + n) (rational_vector_bound T δ b) (field_complexity_bound (b + n) (rational_vector_bound T δ b) E) →
        ∀ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ explicit_constant_family T E δ b,
          CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) := by
  unfold explicit_constant_family
  generalize field_complexity_bound (b + n) (rational_vector_bound T δ b) E = S
  exact (integral_field_bound_of_unramified table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_degree_bound_factorial _ S)
    (place_action_on_set table)
    (fun p _ ι l => (basis_coordinate_norms_eq_one table δ₀ int p ι l).2) b (matrix_family_bound_valid table _)).imp
      (exists_polynomial_presentation int (nine_dvd_degree_bound_factorial _ S)) fun q bound =>
        exists_normalized_theta_gap_basis table δ₀ int bound rfl rfl q

theorem exists_compatible_presentation_candidate : integral_number_field_condition_1 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (integral_basis_coordinate_bound table δ₀ int _ b).imp_right fun q => q (bounded_field_complexity_of_integrality_bound e C h _ _ _ le_rfl)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
