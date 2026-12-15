import P.RationalAdjointSpan_M57200
import P.DifferentialContinuityCondition_M73631
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball
open Matrix Complex Filter Topology Metric
open SiegelGeometry (HomogeneousEliminationData ex)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility exists_integral_lift_of_integer matrix_analytic_on matrix_directional_derivative has_polynomial_relation_on)
open MvPolynomial

def parametrized_analytic_family_condition {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure GradedFunctionSpaceData (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  local_orbit_comparison : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure GradedAnalyticSystem (X : Type) (N : ℕ) extends GradedFunctionSpaceData X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ parametrized_analytic_family_condition (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ parametrized_analytic_family_condition (φ x) f

def graded_system_analytic_polynomial_condition : Prop := ∀ X N (A : GradedFunctionSpaceData X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def analytic_polynomial_condition_96 : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def graded_system_analytic_polynomial_condition_1 : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def analytic_polynomial_condition_10 : Prop := SiegelGeometry.F.special_locus_height_condition → graded_system_analytic_polynomial_condition_1
def analytic_polynomial_family_condition_1 : Prop := ∀ X N (A : GradedAnalyticSystem X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → parametrized_analytic_family_condition (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def analytic_polynomial_hypothesis_2 : Prop := SiegelGeometry.zilber_pink_height_bound_1 → graded_system_analytic_polynomial_condition → analytic_polynomial_family_condition_1
def analytic_differential_condition_3 : Prop := ∀ X N (A : GradedAnalyticSystem X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def analytic_differential_condition_of_extension : Prop := graded_system_analytic_polynomial_condition → analytic_polynomial_condition_96 → graded_system_analytic_polynomial_condition_1 → analytic_polynomial_family_condition_1 → analytic_differential_condition_3
def analytic_polynomial_extension_condition : Prop := ∀ X N (A : GradedAnalyticSystem X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  SiegelGeometry.F.ProjectiveImageCriterion Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, parametrized_analytic_family_condition (A.φ x) fun i y => θ y i
def analytic_polynomial_criterion_11 : Prop := graded_system_analytic_polynomial_condition → analytic_polynomial_family_condition_1 → analytic_differential_condition_3 → analytic_polynomial_extension_condition
def analytic_multivariate_polynomial_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) U y, 0 < M → 3 ∣ M → D.lie_subspace_compatible U y → ∃ (k : ℕ) (A : GradedFunctionSpaceData (D.analytic_sequence_of_auxiliary_hypotheses U y) (D.dyadic_quadratic_valuation_bound U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.OrthogonalTripotentDecomposition M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.OrthogonalTripotentDecomposition M (k * j) f ∧ (∀ γ, real_matrix_condition D.L D.y₀ γ → SeparatingPolynomialData D (k * j) (height_estimate_of_quartic_duplication D γ (k * j) f)) ∧ φ = fun x => f x.1)
def analytic_polynomial_growth : Prop := valuation_reduction_principle → N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → N.theta_locus_cardinality_criterion → analytic_matrix_condition → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.continuous_polynomial_condition_36 → F.multivariate_polynomial_data_condition → smooth_continuity_condition_2 → analytic_matrix_hypothesis → linear_relations_analytic_matrix_condition → finite_family_type → analytic_multivariate_polynomial_condition
def analytic_polynomial_extension_2 : Prop := F.lie_trace_nondegeneracy → analytic_matrix_hypothesis → ClosedProjectiveEmbedding → analytic_multivariate_polynomial_condition → graded_system_analytic_polynomial_condition → F.differentiability_continuity_condition_3
def frame_iteration_condition : Prop := valuation_reduction_principle → N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.uniform_valuative_condition → holds_after_finite_extension.analytic_regularity_3 → smooth_continuity_condition_2 → analytic_matrix_hypothesis → ClosedProjectiveEmbedding → linear_relations_analytic_matrix_condition → finite_family_type → algebraic_specialization_condition_1 → analytic_multivariate_polynomial_condition →
  analytic_polynomial_extension_condition → absolute_value_hypothesis

end finite_scale_index.analytic_on_complex_ball
