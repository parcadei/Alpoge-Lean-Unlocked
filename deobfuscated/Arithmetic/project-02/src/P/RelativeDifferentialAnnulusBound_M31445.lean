import P.ExistsBoundedCounterexampleCondition_M79665
import P.CompatiblePolynomialPresentation_M27302
import P.IsNormalizedClassScaling_M34665

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset Matrix denominator_number_field_valuation_condition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def exists_computable_counterexample_bound (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  (Nat.rfind fun B => Part.some (decide (graded_coefficient_principle T H B fun _ => True))).map (bounded_forms T δ b k H)

def enumerate_explicit_constants (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  let S := field_complexity_bound (b + n) (rational_vector_bound T δ b) E
  let k := (field_degree_bound_1 (b + n) S).factorial
  exists_computable_counterexample_bound T δ b k (field_degree_bound_3 (b + n) (rational_vector_bound T δ b) S + 2 * extension_degree_bound b k ^ 2)

def compute_explicit_constants (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm_1 n)) :=
  enumerate_explicit_constants T (recursive_integrality_bound e C (b + n)) δ b

noncomputable def basis_coordinates_to_algebraic {K : faltings_data} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : base_field :=
  (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsForm_1.relative_differential_annulus_bound {K : faltings_data} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsForm_1 n) :
    intermediate_field_type :=
  (x.1.map (basis_coordinates_to_algebraic β), x.2.map (·.map (Prod.map (basis_coordinates_to_algebraic β) id)))

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
