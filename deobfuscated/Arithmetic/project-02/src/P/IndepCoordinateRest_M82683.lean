import P.ExistsMulNeZero_M85516

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace AnalyticCalculus
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : BoundaryClosedFlags X n} {J : X → ℂ}

theorem indep_coordinate_rest (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_and_connected) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.exists_nearby_value_with_bounded_finset ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem unit_multiplier_one_of_eq (h : U.has_unit_multiplier V J) (hp : V.p = U.p) : U.has_unit_multiplier V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, boundary_condition_const 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end AnalyticCalculus

theorem polynomial_measure_analytic_bound : analytic_chart_condition_2 := by
  intro k sh local_congruence_of_intertwining al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, eva_108⟩ := AnalyticCalculus.exists_independent_differentiable_witness k.analytic_ball_subalgebra sh local_congruence_of_intertwining al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using differentiable_polynomial_eval_2 (U := U) (MvPolynomial.X i))
      (boundary_condition_const 1) (AnalyticCalculus.indep_coordinate_rest sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, AnalyticCalculus.unit_multiplier_one_of_eq hV hp', hp', fun x hx => (eva_108 x hx).1⟩
  · obtain ⟨V, J, hV, hp, eva_108⟩ := AnalyticCalculus.exists_independent_differentiable_witness k.analytic_ball_subalgebra sh local_congruence_of_intertwining al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(eva_108 x hx).1, (eva_108 x hx).2, fun i => by rw [hp]⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
