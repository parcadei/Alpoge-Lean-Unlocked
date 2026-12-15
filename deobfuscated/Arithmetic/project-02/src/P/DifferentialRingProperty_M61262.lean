import P.AlgebraicIndependentOfFieldTower_M15216

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Hyperbolic_1 (Space_1)

open PolynomialInterpolation_4 in
theorem differential_ring_property : witt_coordinate_ring_condition := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := exists_cofinite_character_chart E hA hc
  have hU := H.matrix_bound_of_analytic_bound
  obtain ⟨σ, hσ⟩ : ∃ σ, boundary_action_condition U σ := by
    choose! r hr σ hσ using fun z hz => GeneratedSubspace.exists_local_evaluation_chart (x := z) L.analytic_family_specialization_1 hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := periodic_relation_of_dual_tangent_family hb hφ hψ hψ' hr hr'
  rw [H.derivative_norm_estimate L hσ hψ a hr.1, H.derivative_norm_estimate L hσ hψ' a' hr'.1]
  refine GeneratedSubspace.integral_eq_of_eq_off_exceptional_set (((H.finite_vanishing_hom_set _ (H.germ_control_of_bounded_norm P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, h_mem_1253, h_lt_376⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have h_loc_6245 : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ h_mem_1253)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.germ_control_of_bounded_norm y).1 O _ hO).differentiableAt hn) h_loc_6245
  have key := exists_ad_nilpotent_eigenvector_of_row_pairings (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, h_lt_376] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [h_loc_6245.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, h_lt_376]
    exact fun h => hz.2 ⟨hz.1, h⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
