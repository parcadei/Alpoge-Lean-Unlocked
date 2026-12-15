import P.BoundedLatticePairsOfMem_M20449
import P.ExistsFiniteFiberOffExceptionalSet_M74879

noncomputable section
open Filter Topology
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem polynomial_continuity_of_differential_hypotheses_1 : DifferentialHypotheses → padic_subfield_polynomial_continuity := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : AnalyticLocalSection n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ bounded_lattice_pairs_of_mem π c' c := fun c y m => polynomial_differentiation_condition_1.exists_extension_of_transcendence_basis (v.exists_chart_for_parameter_fiber y) (mem_chart_source _ y) m
  have fb := fun x => polynomial_differentiation_condition_1.exi_113 (π := π) (x := x) v.analytic_germ_comparison_1.1 (v.analytic_germ_comparison_1.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : AnalyticLocalSection n Z.M), bounded_lattice_pairs_of_mem π c' c → differentiable_chart_transitions c → differentiable_chart_transitions c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.exists_chart_for_parameter_fiber y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.exists_chart_for_parameter_fiber y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (polynomial_differentiation_condition_1.local_sections_eq_near_of_eq h (v.exists_chart_for_parameter_fiber y₀) m.1 m.2), q.congr_of_eventuallyEq (polynomial_differentiation_condition_1.local_sections_eq_near_of_eq (v.exists_chart_for_parameter_fiber y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : AnalyticLocalSection n Z.M), bounded_lattice_pairs_of_mem π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ section_linearization c' z = section_linearization c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := polynomial_differentiation_condition_1.exists_siegel_step_lift h m
    have a1 := (polynomial_differentiation_condition_1.local_sections_eq_near_of_eq h (v.exists_chart_for_parameter_fiber _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (polynomial_differentiation_condition_1.local_sections_eq_near_of_eq (v.exists_chart_for_parameter_fiber _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [section_linearization, section_linearization, ← q, ← (v.exists_chart_for_parameter_fiber _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : AnalyticLocalSection n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : AnalyticLocalSection n Z.M), bounded_lattice_pairs_of_mem π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → ResidueBasisLifts μ c W (π y) → ResidueBasisLifts (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, matrix_submodule_bound_combined⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, local_linear_field, local_linear_field, t2, matrix_submodule_bound_combined, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => polynomial_differentiation_condition_1.continuous_at_gram_of_coordinates (v.exists_chart_for_parameter_fiber y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.analytic_germ_comparison_1.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => polynomial_differentiation_condition_1.local_trivialization_of_constant_fibers fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, matrix_submodule_bound_combined⟩ := tg c' c h z q
    rw [local_section_map, local_section_map, matrix_submodule_bound_combined, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), local_section_transform_3 Y.g c' z = local_section_transform_3 Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [local_section_transform_3, local_section_transform_3, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end ProjectiveVarieties_1.centralizes_rational_vector
