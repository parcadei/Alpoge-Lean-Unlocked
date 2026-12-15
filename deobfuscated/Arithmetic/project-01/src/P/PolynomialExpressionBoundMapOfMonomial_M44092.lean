import Mathlib
import P.ArithmeticAction_M12807
import P.ContDiffAtComplexLinearApply_M39456
set_option autoImplicit false
noncomputable section
namespace AlgebraicCoordinates_1.L
open MvPolynomial
open E291425

section
variable {k : Type} [Field k] {N : ℕ}
def bou_100 (f : E291425.DifferentialLieComparison k N) (q : GeneratedDegreeBound k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def PositiveTraceInvolution (f : E291425.DifferentialLieComparison k N) (q : GeneratedDegreeBound k N) : Prop := Prime q ∧ CommonFormallyEtaleHypersurfaceChart q ∧ ∃ l, 0 < l ∧ bou_100 (f.pow l) q
def LieFactorIsomorphism (f : E291425.DifferentialLieComparison k N) : Prop := ∃ q q', PositiveTraceInvolution f q ∧ PositiveTraceInvolution f q' ∧ ¬ Associated q q'
def polynomial_expression_bound_map_of_monomials (n : Fin (N + 1) → k) : GeneratedDegreeBound k N := ∑ i, C (n i) * X i
def cont_diff_and_polynomial_of_linear_generators (v : Fin (N + 1) → k) (q : GeneratedDegreeBound k N) : GeneratedDegreeBound k N := ∑ i, C (v i) * pderiv i q
def polynomial_triple_condition (A B D : GeneratedDegreeBound k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := GeneratedDegreeBound base_field N
abbrev MonomialPhaseOperator (N : ℕ) := E291425.DifferentialLieComparison base_field N

def prime_dvd_pull_iff_prime_dvd : Prop := ∀ N (f : MonomialPhaseOperator N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def analytic_continuation_condition_1 : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → base_field, n ≠ 0 → Prime (polynomial_expression_bound_map_of_monomials n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (polynomial_expression_bound_map_of_monomials n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : base_field, eval (a • p + b • s) A = 0) → polynomial_expression_bound_map_of_monomials n ∣ A
def polynomial_condition_over_number_field : Prop := ∀ (A B D u : P 2) (n : ℕ), CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart B → CommonFormallyEtaleHypersurfaceChart D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → polynomial_triple_condition A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def arithmetic_polynomial_of_analytic_continuation : Prop := analytic_continuation_condition_1 → polynomial_condition_over_number_field
def polynomial_boundedness : Prop := ∀ N (f : MonomialPhaseOperator N), 2 ≤ f.d → (∀ q, Prime q → bou_100 f q → q ^ (f.d - 1) ∣ f.exists_section_derivative_matrix) ∧
  (∀ q l n, bou_100 (f.pow l) q → bou_100 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, PositiveTraceInvolution f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def arithmetic_degree_condition_8 : Prop := prime_dvd_pull_iff_prime_dvd → polynomial_boundedness
def valuation_extension_condition_17 : Prop := ∀ N (f : MonomialPhaseOperator N) (M q : P N), CommonFormallyEtaleHypersurfaceChart M → bou_100 f M → Prime q → q ∣ M → PositiveTraceInvolution f q
def arithmetic_polynomial_family_condition : Prop := prime_dvd_pull_iff_prime_dvd → valuation_extension_condition_17
def not_bounded_parameter_set_of_prime_quadric : Prop := ∀ (f : MonomialPhaseOperator 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ bou_100 f q
def number_field_polynomial_size_condition_1 : Prop := analytic_continuation_condition_1 → polynomial_condition_over_number_field → not_bounded_parameter_set_of_prime_quadric
def field_valuation_hypothesis : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → base_field, v ≠ 0 ∧ n ≠ 0 ∧ polynomial_expression_bound_map_of_monomials n ∣ cont_diff_and_polynomial_of_linear_generators v q ∧
  polynomial_triple_condition (polynomial_expression_bound_map_of_monomials n) (cont_diff_and_polynomial_of_linear_generators w q) q
def arithmetic_coefficient_condition_3 : Prop := analytic_continuation_condition_1 → field_valuation_hypothesis
def not_bounded_parameter_set_of_prime_cubic : Prop := ∀ (f : MonomialPhaseOperator 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ bou_100 f q
def arithmetic_evaluation_condition_6 : Prop := prime_dvd_pull_iff_prime_dvd → analytic_continuation_condition_1 → polynomial_condition_over_number_field → polynomial_boundedness → field_valuation_hypothesis → not_bounded_parameter_set_of_prime_cubic
def number_field_polynomial_bound_78 : Prop := ∀ (σ R : Type) [CommRing R] [Algebra base_field R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ base_field)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def number_field_polynomial_condition_47 : Prop := ∀ (f f' : MonomialPhaseOperator 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def arithmetic_coefficient_bound_2 : Prop := analytic_continuation_condition_1 → number_field_polynomial_bound_78 → number_field_polynomial_condition_47
def ratio_multiplier_intermediate_valuation_condition : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → embedding_family_condition_1 k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ CommonFormallyEtaleHypersurfaceChart M ∧ CommonFormallyEtaleHypersurfaceChart M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → ParameterIdentities γ)
def number_field_polynomial_relation_4 : Prop := analytic_continuation_condition_1 → ratio_multiplier_intermediate_valuation_condition → intermediate_field_degree_condition_29
def bounded_hypersurface_condition_2 : Prop := ∀ (f f' : MonomialPhaseOperator 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → embedding_family_condition_1 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → ParameterIdentities γ ∨ LieFactorIsomorphism f ∨ LieFactorIsomorphism f'
def arithmetic_polynomial_hypothesis_2 : Prop := prime_dvd_pull_iff_prime_dvd → polynomial_boundedness → valuation_extension_condition_17 → not_bounded_parameter_set_of_prime_quadric → not_bounded_parameter_set_of_prime_cubic → number_field_polynomial_condition_47 → ratio_multiplier_intermediate_valuation_condition → bounded_hypersurface_condition_2
def coordinate_projection_polynomial_condition : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (g : MonomialPhaseOperator 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → LieFactorIsomorphism g → ¬ GeneralPosition_1 (c * Module.finrank ℚ K ^ 4) {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x}
def arithmetic_polynomial_condition_4 : Prop := polynomial_boundedness → not_bounded_parameter_set_of_prime_quadric → not_bounded_parameter_set_of_prime_cubic → coordinate_projection_polynomial_condition
def arithmetic_polynomial_condition_71 : Prop := bounded_hypersurface_condition_2 → coordinate_projection_polynomial_condition → intermediate_field_elimination_condition_1

end AlgebraicCoordinates_1.L
