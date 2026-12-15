import P.IsPreconnectedOfLocalIntersections_M50736
import P.DifferentiableOnSubchart_M37499

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace MeasureBounds
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : BoundaryClosedFlags X n} {J : X → ℂ} {π : X' → X}

private theorem compatible_chart_pullback_mono (h : U.has_unit_multiplier V J) (hπ : U.Isc_100 π d) : V.Isc_100 π d :=
  ⟨hπ.1.mono (domain_subset_of_unit_multiplier h), fun x hx => hπ.2 x (domain_subset_of_unit_multiplier h hx)⟩

private theorem differentiable_coordinate_of_unit (h : U.has_unit_multiplier V J) (j : Fin n) : V.is_differentiable_function fun x => U.p x j := by
  have := h.2.2.2.1 _ (differentiable_polynomial_eval_2 (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem pull_differentiable_germ_iff (sh : extend_family_off_zero_locus) (co : padic_subfield_polynomial_continuity) (hU : U.radial_contraction_condition) (h : U.has_unit_multiplier V J) (hπ : U.Isc_100 π d)
    (f : X' → ℂ) : ((mat_100 U V).pull π).DifferentiablePointGerm f ↔ (V.pull π).DifferentiablePointGerm f := by
  have hV := compatible_chart_pullback_mono h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (domain_subset_of_unit_multiplier h)
  constructor
  · intro hf
    have hl : boundary_flag_regularity (mat_100 (U.pull π) (V.pull π)) := by
      refine transition_differentiable sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (domain_mem_nhds_within sh hU h hz)
    exact differentiable_point_germ_mono hl rfl (fun j => differentiable_germ_pull hc (differentiable_coordinate_of_unit h j).1) hf
  · intro hf
    exact differentiable_point_germ_mono (radial_contraction_differentiability sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => differentiable_germ_pull (W := mat_100 U V) hc (differentiable_chart_component h j)) hf

theorem differentiable_on_compatible_pullback (sh : extend_family_off_zero_locus) (co : padic_subfield_polynomial_continuity) (hU : U.radial_contraction_condition) (h : U.has_unit_multiplier V J) (hπ : U.Isc_100 π d)
    {f : X' → ℂ} (hf : (U.pull π).is_differentiable_function f) : (V.pull π).is_differentiable_function f := by
  have hV := compatible_chart_pullback_mono h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (domain_subset_of_unit_multiplier h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine differentiable_on_subchart hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (differentiable_coordinate_of_unit h j))
    (hm _ (h.2.2.2.1 _ (differentiable_inv_discriminant hU.2.1))) hf ((pull_differentiable_germ_iff sh co hU h hπ f).1 ?_)
  exact differentiable_germ_transfer_1 hs hf.1

end MeasureBounds

theorem analytic_differentiability_16 : analytic_differentiability_condition_13 := by
  intro _ bounded_complexity_polynomial_locus sh co _ n X _ U V J hU h
  have hd := subset_closure_of_unit_multiplier sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨MeasureBounds.compatible_chart_pullback_mono h hπ,
    MeasureBounds.preimage_subset_closure_of_covering_1 hπ.1 hd, MeasureBounds.pull_differentiable_germ_iff sh co hU.1 h hπ,
    fun _ hf => MeasureBounds.differentiable_on_compatible_pullback sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, h_mem_2487, -⟩ := h.2.2.1
  rw [h_mem_2487] at hx ⊢
  exact MeasureBounds.preconnected_nonzero_locus bounded_complexity_polynomial_locus sh hU hg.1 ⟨x, hx⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
