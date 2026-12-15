import P.GenericPointDegreeComparison_M86833
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)

theorem analytic_continuation_condition_holds_5 : fiber_joined_in_line_criterion := by
  intro tensor_valuation_bound polynomial_condition_after_extension h_loc_11518 h_loc_10801 h_loc_6638 g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have commuting_span_involution_bound : IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := commuting_span_involution_bound.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := principal_open_analytic_bound tensor_valuation_bound hc hH (commuting_span_involution_bound.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let AttainedValuationBound : conjugate_point_condition g d e → EquivariantFiltrationFamily g e → Prop := fun p bracket_quadratic_form_le =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (exists_invariant_of_bounded_degree S b (p'.1 - b) Set.univ) (1, p'.2) (0, bracket_quadratic_form_le)
  have A1 : ∀ p ∈ S, ∃ bracket_quadratic_form_le, AttainedValuationBound p bracket_quadratic_form_le := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨bracket_quadratic_form_le, abv_100⟩ := h_loc_6638 d _ h S b p.1 r σ commuting_span_involution_bound hb hr h1 h2
    refine ⟨bracket_quadratic_form_le, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually abv_100] with p' a1 a2
    rwa [a1] at a2
  have root_pairing_trichotomy_2 : ∀ p ∈ S, ∀ bracket_quadratic_form_le definable_formula_exists_arrays, AttainedValuationBound p bracket_quadratic_form_le → AttainedValuationBound p definable_formula_exists_arrays → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, bracket_quadratic_form_le) (0, definable_formula_exists_arrays) := by
    intro p hp bracket_quadratic_form_le definable_formula_exists_arrays a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_loc_10801 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_loc_11518 d _ h D S b bracket_quadratic_form_le definable_formula_exists_arrays commuting_span_involution_bound hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have derivative_independence : ∀ q, (b, q) ∈ S → AttainedValuationBound (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : ima_100, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ bracket_quadratic_form_le definable_formula_exists_arrays, AttainedValuationBound p bracket_quadratic_form_le → AttainedValuationBound p' definable_formula_exists_arrays → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, bracket_quadratic_form_le) (0, definable_formula_exists_arrays))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 bracket_quadratic_form_le definable_formula_exists_arrays a1 a2 => ?_) (fun x y _ _ h1 bracket_quadratic_form_le definable_formula_exists_arrays a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (derivative_independence q hq) (derivative_independence q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy bracket_quadratic_form_le definable_formula_exists_arrays a1 a2
    exact (root_pairing_trichotomy_2 x hx _ _ a1 h0).trans (root_pairing_trichotomy_2 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

end SiegelGeometry.weighted_degree_sequence_condition
