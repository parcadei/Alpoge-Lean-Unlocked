import P.CoefficientBoundOfAlgebraicIndependenc_M76272
import P.HomogeneousGluingBaseChange_M09945

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)

section
variable {κ : Type} [Fintype κ]
abbrev specialize_integer_variables (v : κ → ℂ) : MvPolynomial κ AnalyticActionHypotheses →+* ℂ := eval₂Hom AnalyticActionHypotheses.subtype v
abbrev eval_sum_smul_basis (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ AnalyticActionHypotheses →+* ℂ := eval₂Hom (σ.toRingHom.comp AnalyticActionHypotheses.subtype) v
def PolynomialExpressionBound (B : ℝ) (Q : ℕ) (f : MvPolynomial κ AnalyticActionHypotheses) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖eval_sum_smul_basis σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def bounded_transcendence_basis_and_generators (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ AnalyticActionHypotheses), P.Monic ∧ P.eval₂ (specialize_integer_variables x) a = 0 ∧
  ∀ σ v t, P.eval₂ (eval_sum_smul_basis σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def valuation_extension_neighborhood_hypothesis : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ AnalyticActionHypotheses) (b b' : Λ → MvPolynomial κ AnalyticActionHypotheses), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent Alg_100 (ω ∘ j) → (∀ o, ArithmeticProjectorData Q (ω ∘ j) (ω o) ∧ bounded_transcendence_basis_and_generators B Q (ω o) (ω ∘ j)) → PolynomialExpressionBound B Q a → PolynomialExpressionBound B Q a' → specialize_integer_variables ω a' ≠ 0 →
  specialize_integer_variables ω p ≠ 0 → (∀ l, PolynomialExpressionBound B Q (b l) ∧ PolynomialExpressionBound B Q (b' l) ∧ specialize_integer_variables ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', specialize_integer_variables ω (b l') ≠ 0 ∧ (specialize_integer_variables ω (b l') / specialize_integer_variables ω (b' l') - specialize_integer_variables ω (b l) / specialize_integer_variables ω (b' l)) * ω (j i) = specialize_integer_variables ω (b l') / specialize_integer_variables ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ CompatibleTorsionAction ω, specialize_integer_variables v a' ≠ 0 → specialize_integer_variables v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, specialize_integer_variables v (b' l) ≠ 0 ∧ ‖specialize_integer_variables v (b l) / specialize_integer_variables v (b' l)‖ ≤ ρ) →
      ‖specialize_integer_variables v a / specialize_integer_variables v a'‖ ^ N * ‖specialize_integer_variables v p‖ ≤ K * ρ ^ (k * N + k') * ‖specialize_integer_variables v h‖) →
  ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (specialize_integer_variables ω a / specialize_integer_variables ω a'))
    fun o : Option Λ => o.elim 1 fun l => specialize_integer_variables ω (b l) / specialize_integer_variables ω (b' l)
def prepend_two_weights {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def valuation_derivative_condition : Prop := affine_embedding_principle fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, coordinate_expansion_condition z A → 0 < M' → M ∣ M' → D.OrthogonalTripotentDecomposition M' (w * k) a →
  complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (a x) (coordinate_row_pairing z A x)) y → coordinate_row_pairing z A y 0 ≠ 0 ∧ AlgebraicIndependent Alg_100 (prepend_two_weights (coordinate_row_pairing z A y)) ∧
    (IsIntegral (exists_adic_lifting_threshold (prepend_two_weights (coordinate_row_pairing z A y))) (a y / coordinate_row_pairing z A y 0 ^ k) → ArithmeticProjectorData ((Δ + M' + k + 2) ^ c) (prepend_two_weights (coordinate_row_pairing z A y)) (a y / coordinate_row_pairing z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) Alg_100 k (fun _ => a y / coordinate_row_pairing z A y 0 ^ k) fun _ => (Fin.cons 1 (prepend_two_weights (coordinate_row_pairing z A y)) : Fin (differential_anticommutes_with_action D + 1) → ℂ))
def differential_valuation_condition_13 : Prop := unit_valuation_locus_realization → valuation_derivative_condition

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) AnalyticActionHypotheses) (x : Fin e → ℂ)
def WeightedUnitaryPair (f : Fin e → ℂ) : Prop := ∀ j, specialize_integer_variables (x + Pi.single j (f j)) (q j) = 0
def RationalMatrixFamilyBounds (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, WeightedUnitaryPair q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, WeightedUnitaryPair q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def analytic_at_of_summable_monomial_majorant : Prop := ∀ (D : IsHypersurfacePresentation) (M w : ℕ) β (s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → AnalyticParametrization D β →
  (∀ j, D.OrthogonalTripotentDecomposition M w (s · j)) → D.OrthogonalTripotentDecomposition M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → exists_auxiliary_polynomial_degree_bound D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (differential_anticommutes_with_action D) → ℂ) → Fin (differential_anticommutes_with_action D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = prepend_two_weights (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (differential_anticommutes_with_action D + 1)) * ‖s y 0 ^ (differential_anticommutes_with_action D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (differential_anticommutes_with_action D + 1) + 1) ≤
        K * ‖exists_auxiliary_polynomial_degree_bound D β s y‖ ^ (w * (N + 1) * (differential_anticommutes_with_action D + 1))
def valuation_differential_condition_7 : Prop := unit_valuation_locus_realization → polynomial_differentiation_condition_1.minor_vanishing_differential_condition → unit_ball_jacobian_sq_bound → analytic_at_of_summable_monomial_majorant

end finite_scale_index.polynomial_differential_condition_15.H
