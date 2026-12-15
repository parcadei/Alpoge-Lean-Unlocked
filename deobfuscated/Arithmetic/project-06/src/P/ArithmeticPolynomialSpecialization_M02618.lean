import P.WittMonomialEvaluationCondition_M04642
import P.NumberFieldPolynomialProperty_M42872

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def arithmetic_polynomial_specialization_1 : Prop := number_field_coefficient_condition_7 → weight_filtration_submodule_inclusion → number_field_polynomial_property → encoding_polynomial_degree_hypothesis → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (x : PairedCoordinateIndices ι Unit s k) (N : ℝ) (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC_1 k : ℝ)) →
    ∀ i : Fin s, lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl) (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤ degree_weight_3 k s i / constantSizeC_1 k

def local_polynomial_criterion : Prop := number_field_coefficient_condition_7 → has_polynomial_parametrization → weight_filtration_submodule_inclusion → number_field_polynomial_property → number_field_polynomial_condition_17 → arithmetic_polynomial_specialization_1 → encoding_polynomial_degree_hypothesis → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PairedCoordinateIndices ι Unit s k) (N : ℝ)
    (dp : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC_1 k < p → (constantSizeC_1 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → BoundedSpecialization x dq →
    E.lattice_length_condition (paired_variable_data ι κ Unit n s k x) (lattice_pair_comparison p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC_1 k : ℝ)) →
    paired_weight_condition x (fun j _ => g j) τ γ → witt_polynomial_weight_condition p n s k z ρ pl g τ γ

end w_arith.AllDegreesForm_1.DifferentialHypotheses
