import P.DifferentiableOfNormLeSum_M89192
import P.RationalEvalOfProjectiveValuation_M54452
import P.LatticeProductComparison_M41699

noncomputable section

open Set

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Hyperbolic_1 (Space_1)

open AnalyticDifferentiation in
theorem analytic_differentiability_criterion_1 : generator_analytic_derivative_condition := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := exists_projective_relation l hU hE
  have hΔ : ∀ ξ : Space_1 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (exists_valuation_adapted_coordinates ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, eval_rename_first, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : boundary_plane_regularity U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : Space_1 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v wed_100 =>
    (exists_parameter_avoiding_common_zeros hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [project_first_pair]; exact ⟨wed_100, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, wed_100⟩ := GeneratedSubspace.exists_nonzero_multihomogeneous_eval hU.1
    obtain ⟨t, ht⟩ := ht v wed_100
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨plane_boundary_flags U u _, ⟨hU, plane_boundary_radial_contraction l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, differentiable_boundary_coordinate hk (boundary_coordinate_differentiable_germ l hk hU hu' hs h₀) fun p =>
      differentiable_pullback_boundary_projection (hu p) (differentiable_germ_pullback l hk hU hu' hs h₀ (hu' p)), fun f hf => differentiable_germ_pullback l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (project_first_pair _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact rational_eval_of_projective_valuation ht

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
