import Mathlib
import P.ContainsSpecialLinear_M29524

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1

open Metric Polynomial EllipticFunctionArithmetic EllipticFunctionArithmetic.H

noncomputable section

def LevelFieldConditions (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def eventually_zero_of_wronskian_eq_zero : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖complex_differential_factor z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖complex_differential_factor z‖ ≤ ‖deriv complex_differential_factor z‖) ∧
  (∀ z ∈ matrix_point_compatibility, complex_differential_factor z ≠ 0 → complex_differential_factor z ≠ 1728 → deriv complex_differential_factor z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, LevelFieldConditions z ∧ complex_differential_factor z = x) ∧
  (∀ z ∈ matrix_point_compatibility, bounded_relation_complexity_of_projection z ≠ 0) ∧ DifferentiableOn ℂ bounded_relation_complexity_of_projection matrix_point_compatibility ∧ ∀ z ∈ matrix_point_compatibility, ∀ e : ℤ, bounded_relation_complexity_of_projection (z + e) = bounded_relation_complexity_of_projection z
def EquivariantDomainMap (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def lift_bivariate_polynomial_1 {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def singleton_height_bound_iff : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → complex_polynomial_ideal_degree_condition δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), nested_polynomial_order_condition δ G ∧ lift_bivariate_polynomial_1 i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        EquivariantDomainMap G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def polynomial_differentiation_condition_1 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def polynomial_differential_condition_16 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (IsTerm : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), EquivariantDomainMap G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ IsTerm Ω → (∀ u ∈ Ω, IsTerm u ∉ S) → polynomial_branch_condition G IsTerm Ω β →
    polynomial_branch_condition G IsTerm Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, complex_differential_factor (β u) = complex_differential_factor (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = exists_polynomial_mobius_transform γ (β u))
def polynomial_partial_derivative_bound : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (IsTerm : ℂ → ℂ) (Ω : Set ℂ), EquivariantDomainMap G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ IsTerm Ω → (∀ u ∈ Ω, IsTerm u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ matrix_point_compatibility,
      evalEval (IsTerm u) (complex_differential_factor z) G = 0 → ∃ β, polynomial_branch_condition G IsTerm Ω β ∧ β u = z
def polynomial_differential_condition_15 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → lift_bivariate_polynomial_1 i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ complex_zero_locus_of_ideal p →
      ∀ u ∈ Ω, x u ∈ complex_zero_locus_of_ideal p
def polynomial_jacobian_condition_2 : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ matrix_point_compatibility) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), LevelFieldConditions z → ‖exists_polynomial_mobius_transform γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ matrix_point_compatibility, exists_polynomial_mobius_transform (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + eval_product_coeff_relation (m * u₀)) (‖eval_product_coeff_relation (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + eval_product_coeff_relation (m * u₀)) (‖eval_product_coeff_relation (m * u₀)‖ / 2), s + eval_product_coeff_relation (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + eval_product_coeff_relation (m * u₀))‖ / ‖eval_product_coeff_relation (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + eval_product_coeff_relation (m * u)) = u ∧
      ‖eval_product_coeff_relation (m * u) - eval_product_coeff_relation (m * u₀)‖ ≤ ‖eval_product_coeff_relation (m * u₀)‖ / 4
def complex_level_condition (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def polynomial_rank_condition_6 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), ContainsSpecialLinear_1 M → nested_polynomial_order_condition M G → EquivariantDomainMap G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → polynomial_branch_condition G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), LevelFieldConditions (β t)) → ∀ t ∈ ball c (ρ / T 3 M), complex_level_condition M (β t)
def polynomial_coordinate_transform (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + eval_product_coeff_relation (((12 * M.factorial : ℕ) : ℂ) * u)
def polynomial_differential_relation : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), ContainsSpecialLinear_1 M → nested_polynomial_order_condition M G → EquivariantDomainMap G S →
    (∀ u ∈ RationalBoxApproximation a b, polynomial_coordinate_transform M s u ∉ S) → polynomial_branch_condition G (polynomial_coordinate_transform M s) (RationalBoxApproximation a b) β →
    (∃ u ∈ Wro_100 a b 100, LevelFieldConditions (β u)) → ∃ e : ℤ, ∀ u ∈ RationalBoxApproximation a b, β (u + 1) = β u + e
def polynomial_derivative_growth_condition : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), ContainsSpecialLinear_1 M → nested_polynomial_order_condition M G →
    EquivariantDomainMap G S → (∀ u ∈ RationalBoxApproximation a b, polynomial_coordinate_transform M s u ∉ S) → polynomial_branch_condition G (polynomial_coordinate_transform M s) (RationalBoxApproximation a b) β →
    (∀ u ∈ RationalBoxApproximation a b, β (u + 1) = β u + e) → (∃ u ∈ Wro_100 a b ((M : ℝ) ^ 4), LevelFieldConditions (β u)) →
      ∀ u ∈ Wro_100 a b ((M : ℝ) ^ 4), complex_level_condition M (β u)
def polynomial_differential_condition_11 : Prop :=
  ∀ (M : ℕ) (S Adj_101 : Finset ℂ), ContainsSpecialLinear_1 M → S.Nonempty → S.card ≤ M → (∀ t ∈ Adj_101, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ Adj_101, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def complex_coordinate_family_condition (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxiliaryPolynomialBounds (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def analytic_coordinate_family_condition_on {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def uniform_polynomial_derivative_bound : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    ContainsSpecialLinear_1 M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, nested_polynomial_order_condition M (G k)) →
    (∀ k ∈ S₀, polynomial_branch_condition (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, complex_differential_factor (β u k) ≠ 0 ∧ complex_differential_factor (β u k) ≠ 1728) → analytic_coordinate_family_condition_on S₀ β (ball c ρ) →
      complex_coordinate_family_condition M S₀ β (ball c (ρ / 16))
def polynomial_differentiability_condition : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), ContainsSpecialLinear_1 M → S₀.card ≤ 4 → (∀ k ∈ S₀, nested_polynomial_order_condition M (G k)) →
    (∀ k ∈ S₀, polynomial_branch_condition (G k) (polynomial_coordinate_transform M s) (RationalBoxApproximation a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ RationalBoxApproximation a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ RationalBoxApproximation a b, complex_differential_factor (β u k) ≠ 0 ∧ complex_differential_factor (β u k) ≠ 1728) → analytic_coordinate_family_condition_on S₀ β (RationalBoxApproximation a b) →
      complex_coordinate_family_condition M S₀ β (Wro_100 a b 2)
def mv_polynomial_differential_condition : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : FinitePadicDifferentialData n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ matrix_point_compatibility) →
    (∀ u ∈ Ω, complex_coordinate_transform_1 (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, complex_differential_factor (β u i) ≠ complex_differential_factor (β u' i)) → analytic_coordinate_family_condition_on S₀ β Ω
structure ProjectiveImageCriterion (M : ℕ) {n : ℕ} (C : FixedPairDecomposition n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  rational_matrix_algebra_extension_condition : G i = X - Polynomial.C X
  polynomial_condition_on_support : ∀ k ∈ C.S, nested_polynomial_order_condition M (G k)
  reg : ∀ k ∈ C.S, EquivariantDomainMap (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  mem_of_analytic_continuation : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def polynomial_differential_condition_13 : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : FixedPairDecomposition n) (i : Fin n), ContainsSpecialLinear_1 M → n ≤ M →
    δ ≤ M → p.IsPrime → complex_polynomial_ideal_degree_condition δ p → C.V = complex_zero_locus_of_ideal p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, ProjectiveImageCriterion M C i G S
def polynomial_derivative_condition_4 : Prop :=
  ∀ (M n : ℕ) (C : FixedPairDecomposition n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (IsTerm : ℂ → ℂ)
    (Ω U : Set ℂ), ContainsSpecialLinear_1 M → n ≤ M → ProjectiveImageCriterion M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ IsTerm Ω → (∀ u ∈ Ω, IsTerm u ∉ S) →
      ∃ AnalyticParametrization : Finset (ℂ → Fin n → ℂ), AnalyticParametrization.card ≤ M ^ M ∧
        (∀ β ∈ AnalyticParametrization, (∀ k ∈ C.S, polynomial_branch_condition (G k) IsTerm Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, complex_coordinate_transform_1 (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, LevelFieldConditions (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = IsTerm u → ∃ β ∈ AnalyticParametrization, x = complex_coordinate_transform_1 (β u)
def level_coordinate_family_constant_off_set (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, complex_level_condition M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ complex_coordinate_family_condition M S₀ β U
def bounded_complex_curve_cover : Prop :=
  ∀ (M n : ℕ) (C : FixedPairDecomposition n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (Adj_101 : Finset (Fin n → ℂ)), ContainsSpecialLinear_1 M → n ≤ M → ProjectiveImageCriterion M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : FinitePadicDifferentialData n, Over P C → Indep P S₀) → (∀ x ∈ Adj_101, x ∈ C.V) →
      ∃ (vanish_of_mul_vec_eq_zero : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        vanish_of_mul_vec_eq_zero.card ≤ exists_ring_maps_with_nilpotent_images 5 M ∧ Ps.card ≤ exists_ring_maps_with_nilpotent_images 5 M ∧ (∀ P ∈ Ps, level_coordinate_family_constant_off_set M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ Adj_101, x ∈ vanish_of_mul_vec_eq_zero ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = complex_coordinate_transform_1 (P.1 u)

def differential_polynomial_bound_2 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (Adj_101 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ Adj_101, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ Adj_101, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 0 (x u))) → (i' = k' → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → RationalShadowApproximation z δ (Adj_101 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (evaluation_pair_mem_relation S i k i' k') ℂ,
        (∃ α ∈ supported_multiindices J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ Adj_101, ∑ α ∈ supported_multiindices J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : evaluation_pair_mem_relation S i k i' k' => τ u s) (Q α) * pow_smul_mem_filtration (x u) α = 0
def differential_polynomial_relation_1 : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), ContainsSpecialLinear_1 M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : differential_index_type (z - 1), Fintype.card (indexed_polynomial_data_2 J'.1 δ') ≤ m) → exists_ring_maps_with_nilpotent_images 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → indexed_monomial_sum_vanishes_on z δ' c x U →
      AdmissiblePolynomialFamily c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (approximation_order δ' ε : ℝ) + 2))) U →
        RationalShadowApproximation (z - 1) (approximation_order δ' ε) U x
def mobius_matrix_entry_bound : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → mobius_relation g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def polynomial_derivation_bound_1 : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    ContainsSpecialLinear_1 M → 1 ≤ h → h ≤ M → level_coordinate_family_constant_off_set M S (evaluation_pair_mem_relation S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ Adj_101 : Finset ℂ, (∀ u ∈ Adj_101, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        mobius_relation g (β u i) (β u k) ∧ mobius_relation g' (β u i') (β u k') ∧
        (i = k → is_congruence_matrix g) ∧ (i' = k' → is_congruence_matrix g')) →
      (Adj_101.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def matrix_descent_condition : Prop := polynomial_differential_condition_13 → bounded_complex_curve_cover → polynomial_derivation_bound_1 → erdos_szemeredi_condition_1

def bounded_complex_self_relation : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x → IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y →
          (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x).natDegree ≤ m → (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) y).natDegree ≤ m →
            ¬ IsCM_1 x → complex_polynomial_relation N x y → (N : ℝ) ≤ (2 * A * m) ^ exists_integral_lift_of_integer B) ∧
        ∀ x : ℂ, IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x → (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) x).natDegree ≤ m → IsCM_1 x →
          complex_size_condition ((2 * A * m) ^ exists_integral_lift_of_integer B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ exists_integral_lift_of_integer B ∧ complex_polynomial_relation N x x
def PeriodGrowthBounds : Prop := erdos_szemeredi_condition_1 → bounded_complex_self_relation → square_corner_polynomial_hypothesis_1 ∧ erdos_szemeredi_condition

end

end ContinuousDifferentiability_1
