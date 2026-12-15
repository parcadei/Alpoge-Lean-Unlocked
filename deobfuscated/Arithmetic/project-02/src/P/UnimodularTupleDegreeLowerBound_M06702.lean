import P.LocalTupleWeight_M38407

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_decomposition_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y : A.M.F) (R : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.finrank_adjoin_le_card_of_galois_labels (y.step i)

def unimodular_tuple_degree_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ), e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 → 1 ≤ E.arithmetic_compatibility_of_three_comparisons →
    ∑ v, -A.D (E.z v) - 300 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ A.dg.deg (E.map_111 e)

def number_field_prime_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg S + A.B.local_component_lifting (PolynomialMatrixMethods.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).exi_108 (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 e))) +
        A.dg.deg (S.map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 e))) + 2 * scaled_observable_preserves_invariant_tensors (e + 1)

def standard_map_degree_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg (S.map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e))) ≤ A.dg.deg S + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1)

def successor_degree_estimate : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k), E.uniform_polynomial_criterion (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.map_111 e) - A.dg.deg (E.map_111 (e + 1)) + A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e)) +
        4 * scaled_observable_preserves_invariant_tensors (2 * e + 2)

def prime_log_weight_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k), E.uniform_polynomial_criterion (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, local_tuple_weight A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.exi_113 (0, 1)) + 400 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
