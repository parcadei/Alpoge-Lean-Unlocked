import P.AnalyticLocalSection_M20876
set_option autoImplicit false

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

open Filter Topology

theorem continuous_evaluation_condition_holds : analytic_continuation_of_differential_subfield := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, h_arg_9960, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, h_arg_4643, -⟩ := hcov p0 hp0 hw0
  obtain ⟨h_arg_416, hmem⟩ := h_arg_9960 σ h_arg_4643
  have h_loc_490 : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : conjugate_point_condition g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (h_arg_416 w hw))
  have eventually_transfer_to_alg_closed_fields : ∀ G : conjugate_point_condition g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (h_arg_416 _ hw0).continuousAt, ?_⟩
    filter_upwards [h_loc_490.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (eventually_transfer_to_alg_closed_fields F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨tez_100, hw1, eva_108⟩ := h1
    have exi_115 : (fun w => F' (w, σ w)) =ᶠ[𝓝 tez_100] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) tez_100 hw1).continuousAt.eventually_ne eva_108,
        h_loc_490.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact eventually_transfer_to_alg_closed_fields F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 exi_115 hw

end finite_scale_index.holds_after_finite_extension
