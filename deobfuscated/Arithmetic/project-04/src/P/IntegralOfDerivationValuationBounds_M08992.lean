import P.DifferentiableGermTransfer_M68059
import P.OpenSectionFamily_M03102
import P.PairedIntegralsCongr_M85402

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure DenseFlagRestriction (Y Z : BoundaryClosedFlags X n) (J : X → ℂ) : Prop where
  left : Y.radial_contraction_condition
  right : Z.radial_contraction_condition
  domain_eq_nonzero_locus : ∃ h, Y.DifferentiablePointGerm h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  pull_differentiable_germ_iff : ∀ f, (mat_100 Y Z).DifferentiablePointGerm f ↔ Z.DifferentiablePointGerm f
  differentiable_germ : Z.DifferentiablePointGerm J
  valuation_estimate_of_polynomial_relations : ∀ x ∈ Z.Ω, J x ≠ 0
  weight_integral_eq_double_sum : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.paired_integrals_eq_diagonal g = Y.paired_integrals_eq_diagonal fun x => ‖J x‖ₑ ^ 2 * g x

theorem continuous_on_fiber_sum {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := exists_open_sections_through_fiber hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.section_apply_eq i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => sum_eq_sum_of_bijective (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem dense_flag_restriction_pullback (sh : extend_family_off_zero_locus) (co : padic_subfield_polynomial_continuity) (ch : analytic_extension_condition_1) (cm : chart_integral_change_of_variables) {U V : BoundaryClosedFlags X n}
    {J : X → ℂ} {π : X' → X} (hU : U.radial_contraction_and_connected) (h : U.has_unit_multiplier V J) (hπ : U.Isc_100 π d) :
    DenseFlagRestriction (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, h_arg_455, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, h_arg_1442, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, h_mem_2487, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) h_mem_2487⟩
  · refine measure_mono_null ?_ (volume_image_diff_eq_zero sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [h_arg_1442, h_arg_455, cm n X U V J hU h _
      (continuous_on_fiber_sum hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace DenseFlagRestriction
variable {Y Z : BoundaryClosedFlags X n} {J f g : X → ℂ}

theorem prime_power_window_of_initial_subset (h : DenseFlagRestriction Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.domain_eq_nonzero_locus
  exact hu ▸ sep_subset _ _

theorem integral_of_derivation_valuation_bounds (h : DenseFlagRestriction Y Z J) (hf : Y.DifferentiablePointGerm f) : Z.DifferentiablePointGerm f := (h.pull_differentiable_germ_iff f).1 (differentiable_germ_transfer_1 h.prime_power_window_of_initial_subset hf)

theorem integral_frame_root_estimate (sh : extend_family_off_zero_locus) (h : DenseFlagRestriction Y Z J) (hf : Y.DifferentiablePointGerm f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.prime_power_window_of_initial_subset
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end DenseFlagRestriction

theorem span_closed_function_comparison {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
