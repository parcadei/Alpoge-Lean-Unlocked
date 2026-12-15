import P.BoundedLatticePairsOfMem_M20449
import P.ExistsFiniteFiberOffExceptionalSet_M56554

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuous_polynomial_condition_of_differential : DifferentialHypotheses → padic_subfield_polynomial_continuity → smooth_coordinate_condition_descent := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x integral_of_derivation_valuation_bounds hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (local_section_map w' (c' i)) z ∧
      dist_le_of_approximates_linear (local_linear_field (μ ∘ π) (c' i) z) = dist_le_of_approximates_linear (fderiv ℝ (local_section_map w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, exists_simple_lie_algebra_realization k (f' ∘ (c' i).symm) (c x) = ∑ j, local_section_map w' (c' i) (c x) j * local_section_transform_3 Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 integral_of_derivation_valuation_bounds) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have polynomial_eval_at_point : local_section_map (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, local_section_map w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, local_section_map w' (c' i) z = section_linearization c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change section_linearization c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [mv_polynomial_differential_condition.exi_113 hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have upper_half_plane_twist : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [mv_polynomial_differential_condition.exi_113 hz.2 f']
    rfl
  have mF := mv_polynomial_differential_condition.mul_volume_ball_le_lintegral_of_circle_average _ upper_half_plane_twist fun i => (H i).2.1
  refine ⟨⟨integral_of_derivation_valuation_bounds, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, polynomial_eval_at_point.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := mv_polynomial_differential_condition.mul_volume_ball_le_lintegral_of_circle_average _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine mv_polynomial_differential_condition.complex_projection_average_eq hc.analytic_germ_comparison_1.1 (coordinate_relation_set n) _ _ fun i => ?_
    obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := U i z (hz.1 i)
    have e : local_linear_field (μ ∘ π) (c' i) z = local_linear_field μ c z := by
      simp only [local_linear_field, Function.comp_apply, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [exists_simple_lie_algebra_realization, mF.2, polynomial_eval_at_point.self_of_nhds]
    refine mv_polynomial_differential_condition.complex_average_eq_weighted_sum _ _ _ _ _ (fun j => local_section_transform_3 Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, -⟩ := U i _ (t0 i)
    have e : local_section_transform_3 Y.g (c' i) (c x) = local_section_transform_3 Z.g c (c x) := by
      rw [local_section_transform_3, local_section_transform_3, hc.g, u1, mem_subfield_of_algebraic_sequence]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end ProjectiveVarieties_1.centralizes_rational_vector
