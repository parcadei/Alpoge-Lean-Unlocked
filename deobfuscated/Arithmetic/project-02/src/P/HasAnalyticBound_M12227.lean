import P.TwoByTwoMatrix_M96569
import P.FiniteArithmeticCondition_M99754

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

def has_analytic_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toNormalizedMeasureAction.GeneratedSublattice S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (cast_int_matrix A.F t)) +
      A.B.local_component_lifting t S ≤ Fin_101.eta_100 (S.map (cast_int_matrix A.F t)) * Real.log q + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ)

def matrix_map_degree_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toNormalizedMeasureAction.GeneratedSublattice Λ →
    A.dg.deg (PrimeMatrixMethods.lattice_product_comparison (cast_int_matrix A.F t) Λ) ≤
      A.dg.deg (Λ.exi_108 (cast_int_matrix A.F t)) + scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ)

def analytic_bound_number_field_prime_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toNormalizedMeasureAction.GeneratedSublattice Λ → 1 ≤ N → valued_linear_size t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).sum_index_submodule Λ).map (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_matrix_error ℓ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) ((⊤ : A.M.Sub ι).sum_index_submodule Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.exi_108 (cast_int_matrix A.F t))

def degree_eq_neg_sum : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k), A.dg.deg (PrimeMatrixMethods.lam E.z E.R) = ∑ v, -A.D (E.z v)

def number_field_prime_condition_8 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.arithmetic_compatibility_of_three_comparisons → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
      ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).toReal -
      90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ A.dg.deg (E.map_111 e)

def degree_eq_zero_fin_empty : Prop := ∀ (A : MaskedCoefficientBounds) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def has_prime_divisor : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (s : A.Pol_101), E.uniform_polynomial_criterion ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (unimodular_atlas_subspace E s (e + 1)) ≤ A.dg.deg (unimodular_atlas_subspace E s e) +
      A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (e + 1)).map (binary_monomial_row ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def is_split_prime : Prop :=
  ∀ (A : MaskedCoefficientBounds) (s : A.Pol_101) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg S - e * (e * (Real.log 2 + lie_hom_of_commutator s) + number_field_prime_constant A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (integer_matrix_to_field (symmetric_power_matrix (two_by_two_matrix s) e)))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
