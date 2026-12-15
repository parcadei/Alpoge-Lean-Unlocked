import Mathlib
import P.EquivariantDomainMap_M37619
import P.FlatBoundOfSurjectiveTests_M20251
import P.PolynomialExpressionBoundMapOfMonomial_M10695

set_option autoImplicit false

namespace PolynomialMatrix_4.analytic_function_continuity_condition

open ContinuousDifferentiability_1.K ContinuousDifferentiability_1.K.ContinuousDerivative_3 ContinuousDifferentiability_1.K.DifferentialContinuity_1 ContinuousDifferentiability_1.K.DifferentiableMaps_1 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_ne_zero_319 μ ι : Type} [Fintype κ] [Fintype h_ne_zero_319] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem fderiv_apply_coordinate {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem differential_order_of_coordinates {X : Type} {C : ScaledLaurentMonomialData X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, GeneratedDegreeBound C d fun x => F x i) : differential_order_condition_1 C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (generated_degree_finset_sum Finset.univ fun i => generated_degree_const_mul (h i) _)

theorem cont_diff_on_sum_elim {H : X → h_ne_zero_319 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem fderiv_sum_elim {H : X → h_ne_zero_319 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [fderiv_apply_coordinate (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(fderiv_apply_coordinate h ζ i).symm, (fderiv_apply_coordinate h' ζ i).symm]

structure ControlledDifferential (C : ScaledLaurentMonomialData X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  group_action_of_lie_data : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, differential_order_condition_1 C M fun x => m x (fderiv ℝ l x (ξ x e))
  cont_diff_and_polynomial_of_linear_generators : ∀ j, GeneratedDegreeBound C M (ψ j)
  norm_sq_mul_pow_le_sum_of_squares : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end PolynomialMatrix_4.analytic_function_continuity_condition
