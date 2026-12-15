import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem radial_contraction_map_zero (l : EquivariantRadialContraction) (X : Type) [TopologicalSpace X]
    (C : BoundaryClosedFlags X 1) (hC : C.radial_contraction_condition) : C.residue_degree_eq_finrank_of_surjective 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have orbit_height : C.is_differentiable_function f := (l.germ_control_of_bounded_norm 1 X C hC).1 1
  have eva_108 : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f orbit_height eva_108
  have h_loc_24996 : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [h_loc_24996] at h

theorem polynomial_measure_continuity : analytic_continuation_condition_17 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, h_loc_5964⟩ := l.level_seven_fiber_relations X C hC
  have h1 := hE X C k β e σ r B m hC h_loc_5964 hB hm
  have h0 := hE X C k β e σ r 0 1 hC h_loc_5964 (l.germ_control_of_bounded_norm 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := radial_contraction_map_zero l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [BoundaryClosedFlags.prime_matrix_condition_of_siegel_geometry]
  push_cast at h0 ⊢
  linarith

end w_arith.PolynomialLinearAlgebra_1.Count_1
