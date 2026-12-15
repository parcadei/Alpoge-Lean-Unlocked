import P.ExistsNearbyNonroot_M68002

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem continuous_measure_derivative_property : analytic_root_condition := by
  intro norm_lt_one_of_trace_bounds sh field_tower_derivation_property_of_uniformity n X _ U f hU hf
  classical
  choose r hr σ hσ h_loc_12867 using fun x (hx : x ∈ U.Ω) => exists_local_evaluation_chart sh hU hx
  let D : Fin n → X → ℂ := fun j x =>
    if hx : x ∈ U.Ω then fderiv ℂ (f ∘ σ x hx) (U.p x) (Pi.single j 1) else 0
  have key : ∀ O τ, U.evaluation_chart_condition O τ → ∀ ξ ∈ O, ∀ j, fderiv ℂ (f ∘ τ) ξ (Pi.single j 1) = D j (τ ξ) := by
    intro O τ hτ ξ hξ j
    obtain ⟨hm, hp⟩ := hτ.2.2 ξ hξ
    have he : τ =ᶠ[𝓝 ξ] σ _ hm := eventually_eq_of_sections_eq sh hU hτ (hσ _ hm) hξ
      (by rw [hp]; exact mem_ball_self (hr _ hm)) (by have := h_loc_12867 _ hm; rw [hp] at this; exact this.symm)
    simp only [D, dite_eq_left hm, hp]
    rw [(he.fun_comp f).fderiv_eq]
  refine ⟨D, fun j => ?_, key⟩
  obtain ⟨a, c, hc, C, hC, hL⟩ := exists_uniform_differentiable_family_bound sh field_tower_derivation_property_of_uniformity hU (F := fun _ : Unit => f) fun _ => hf
  refine differentiable_of_weighted_bound (a := a) (C := C) (fun O τ hτ => ?_) fun x hx => ?_
  · have han := (((norm_lt_one_of_trace_bounds.analytic_ball_subalgebra n O hτ.1).1 _ (hf.1 O τ hτ)).1.fderiv).differentiableOn
    exact (han.clm_apply (differentiableOn_const (Pi.single j 1))).congr fun ξ hξ => (key O τ hτ ξ hξ j).symm
  · have hρ : 0 < tangent_minor_cross_identity U.Δ (U.p x) := (minor_pos_iff_eval_ne_zero _ _).2 (hU.2.1 x hx)
    have h_subset_79 := pow_pos hρ a
    have hs : 0 < min (r x hx) (c * tangent_minor_cross_identity U.Δ (U.p x)) := lt_min (hr x hx) (mul_pos hc hρ)
    have hL' := hL _ _ _ (evaluation_chart_condition_mono (hσ x hx) isOpen_ball (ball_subset_ball (min_le_left _ _)))
      (min_le_right _ _) ()
    have hb : ‖fderiv ℂ (f ∘ σ x hx) (U.p x)‖ ≤ C / tangent_minor_cross_identity U.Δ (U.p x) ^ a := by
      refine norm_fderiv_le_of_lip' ℂ (by positivity) ?_
      filter_upwards [ball_mem_nhds _ hs] with ζ hζ
      rw [div_mul_eq_mul_div, le_div_iff₀' h_subset_79]
      exact hL' ζ hζ
    have h1 : ‖D j x‖ ≤ C / tangent_minor_cross_identity U.Δ (U.p x) ^ a := by
      simp only [D, dite_eq_left hx]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Pi.norm_single, norm_one, mul_one]
    rwa [le_div_iff₀' h_subset_79] at h1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
