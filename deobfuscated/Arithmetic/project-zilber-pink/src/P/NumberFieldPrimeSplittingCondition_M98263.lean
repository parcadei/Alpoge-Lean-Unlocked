import P.UnimodularTupleDegreeLowerBound_M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_splitting_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.uniform_polynomial_criterion (0, 1) → u ≠ 0 →
    E.uniform_polynomial_criterion ((u : A.F), 1) → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.model_at_level e).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * E.lie_representation_of_adjoint_generation e) -
        2 * R * (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 e) (E.map_111 e)).toReal ≤
      A.B.local_subspace_mass ℓ ((E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev u e))) ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))

def padic_tuple_weight_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.uniform_polynomial_criterion (0, 1) → u ≠ 0 →
    E.uniform_polynomial_criterion ((u : A.F), 1) → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration z R →
    padicValInt ℓ u * ((E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) - 2 * R * local_tuple_weight A E ℓ ≤
      (A.exi_101 ℓ).b (E.exi_113 ((u : A.F), 1)) ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
