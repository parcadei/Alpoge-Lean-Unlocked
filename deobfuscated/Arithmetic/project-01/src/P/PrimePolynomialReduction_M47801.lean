import P.PolynomialWitnessCondition_M55637
import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_weights augmented_exponent weighted_polynomial_atlas_transform augmented_variable_hom weighted_polynomial_submodule polynomial_relation_existence_condition mv_polynomial_presentation_condition)

def teichmuller_scaling_eval : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)), F ∈ weighted_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ N →
  ∀ (x : augmented_variable_index ι Unit s → witt_vector_ring p) (c : PrimeLocalAnalysis.padic_matrix_set_transform p),
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l) F = c ^ N * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x F

def transform_preserves_witt_evaluation : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)) (x : augmented_variable_index ι Unit s → witt_vector_ring p), (x aeval_sum_eq_zero_iff).coeff 0 = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E F) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x F

def scaled_witt_evaluation_formula : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)) (x : augmented_variable_index ι Unit s → witt_vector_ring p) (v : witt_vector_ring p), 0 < n →
    (x aeval_sum_eq_zero_iff).coeff 0 = 1 → v * x aeval_sum_eq_zero_iff = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => v ^ exists_integral_lift_of_integer n k τ l * x (Sum.inl l)) P

def polynomial_ring_hypothesis : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)),
  augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (augmented_weights n k τ) E →
  ∀ (m : witt_vector_ring p) (z' : augmented_variable_index ι Unit s → witt_vector_ring p), m * z' aeval_sum_eq_zero_iff = 1 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ z' (weighted_polynomial_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E (augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) P = 0

def prime_polynomial_reduction_2 : Prop := polynomial_relation_existence_condition → mv_polynomial_presentation_condition → teichmuller_scaling_eval → transform_preserves_witt_evaluation → scaled_witt_evaluation_formula → polynomial_ring_hypothesis

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
