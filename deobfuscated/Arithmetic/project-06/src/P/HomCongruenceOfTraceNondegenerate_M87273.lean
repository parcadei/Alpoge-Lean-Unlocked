module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst subfield_descent_condition)
open Fintype (card)

def hom_congruence_of_trace_nondegenerate (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) + 2

def trace_congruence_size (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (trace_congruence_size a A L m n k + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L (n - k) + submodule_dimension_bound_of_span a 1))

def tangent_minor_cross_identity (a A L m n i : ℕ) : ℕ := trace_congruence_size a A L m n (n - i)

def rational_coordinate_bound (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → w_arith.has_negligible_height N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, projective_point_field_condition X (size L) (ρ i)) ∧ polynomial_coordinate_family_condition U (fun i => subst p (ρ i)) ω

def is_degree_preserving : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def bivariate_polynomial_condition : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  polynomial_coordinate_family_condition U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      coefficient_height H' ≤ H.totalDegree ^ H.totalDegree * coefficient_height H ∧
      polynomial_coordinate_family_condition (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def is_adapted_specialization : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → w_arith.has_negligible_height (size ℓ) m J H →
    size ℓ ^ size ℓ * coefficient_height H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def SiegelGeneratorStep : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ rational_coordinate_bound (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ rational_coordinate_bound (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def degree_growth_bounds : Prop := ∀ a A L i : ℕ, submodule_dimension_bound_of_span a 3 ≤ A → 0 < L →
  L ≤ hom_congruence_of_trace_nondegenerate a A L i ∧ hom_congruence_of_trace_nondegenerate a A L i ≤ hom_congruence_of_trace_nondegenerate a A L (i + 1) ∧ hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * i + 1) * L

def genus_power_bound_2 : Prop := ∀ a A L n : ℕ, submodule_dimension_bound_of_span a 3 ≤ A → 0 < L → n ≤ a →
  A * (hom_congruence_of_trace_nondegenerate a A L n + submodule_dimension_bound_of_span a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def tangent_minor_recurrence_bounds : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), submodule_dimension_bound_of_span a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < tangent_minor_cross_identity a A L m n i ∧ m ≤ tangent_minor_cross_identity a A L m n i ∧
    4 * ((tangent_minor_cross_identity a A L m n i + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → tangent_minor_cross_identity a A L m n i = 2 * (tangent_minor_cross_identity a A L m n (i + 1) + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L (i + 1) + submodule_dimension_bound_of_span a 1)))

def valued_derivation_condition_1 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → submodule_dimension_bound_of_span a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  rational_coordinate_bound (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + submodule_dimension_bound_of_span a 1)) : ℕ) * Real.log X' ≤ J ∧
      rational_coordinate_bound (size (A * (L' + submodule_dimension_bound_of_span a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def local_derivation_condition : Prop := absolute_value_integral_condition → absolute_value_integrality_condition_2 → valued_derivation_condition_1 → arithmetic_polynomial_condition

def polynomial_identity_condition_7 : Prop := subfield_descent_condition → bivariate_polynomial_condition
def cone_tangent_specialization_condition : Prop := is_degree_preserving → bivariate_polynomial_condition → is_adapted_specialization → SiegelGeneratorStep
def coefficient_bound_6 : Prop := degree_growth_bounds → genus_power_bound_2 → tangent_minor_recurrence_bounds
def valued_derivation_of_siegel_generator_step : Prop := SiegelGeneratorStep → degree_growth_bounds → tangent_minor_recurrence_bounds → valued_derivation_condition_1

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
