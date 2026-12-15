import P.ExistsLocalEvaluationCharts_M18942
import P.IsCoveringMapOnCompOfFiniteFiber_M34512

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.GeneratedSubspaceIntegration
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : BoundaryClosedFlags X n} {π : X' → X}

theorem radial_contraction_pull (hU : U.radial_contraction_condition) (hπ : U.Isc_100 π d) : (U.pull π).radial_contraction_condition := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := is_covering_map_on_comp_of_finite_fiber (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem pull_rank_eq_mul (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (hπ : U.Isc_100 π d) : (U.pull π).finrank_adjoin_le_card_of_galois_labels = d * U.finrank_adjoin_le_card_of_galois_labels := by
  obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hU.1
  rw [← (sh n X' _ (radial_contraction_pull hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := encard_preimage_of_constant_fibers (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).exists_nearby_value_with_bounded_finset ξ = π ⁻¹' U.exists_nearby_value_with_bounded_finset ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem evaluation_chart_comp (hπ : U.Isc_100 π d) {O : Set (Space_1 n)} {σ : Space_1 n → X'} (h : (U.pull π).evaluation_chart_condition O σ) :
    U.evaluation_chart_condition O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem differentiable_germ_pull (hπ : U.Isc_100 π d) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) : (U.pull π).DifferentiablePointGerm (f ∘ π) :=
  fun O _ h => hf O _ (evaluation_chart_comp hπ h)

theorem differentiable_on_compatible_pullback (hπ : U.Isc_100 π d) {f : X → ℂ} (hf : U.is_differentiable_function f) : (U.pull π).is_differentiable_function (f ∘ π) := by
  obtain ⟨integral_of_derivation_valuation_bounds, a, C, h⟩ := hf
  exact ⟨differentiable_germ_pull hπ integral_of_derivation_valuation_bounds, a, C, fun z hz => h _ hz⟩

theorem separated_basis_data_pullback (hπ : U.Isc_100 π d) {B : X → ℝ} (hB : U.SeparatedBasisData B) : (U.pull π).SeparatedBasisData (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => differentiable_on_compatible_pullback hπ (hW i), fun z hz => h _ hz⟩

theorem meromorphic_unit_pullback (hπ : U.Isc_100 π d) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) : (U.pull π).IsMeromorphicUnitAtCusp (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (separated_basis_data_pullback hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem unit_multiplier_pullback (hπ : U.Isc_100 π d) {V : BoundaryClosedFlags X n} {J : X → ℂ} (hd : 0 < d) (hV : U.has_unit_multiplier V J)
    (hm : ∀ f, (U.pull π).is_differentiable_function f → (V.pull π).is_differentiable_function f) : (U.pull π).has_unit_multiplier (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, h_mem_2487, hp⟩, -, blo_104, hJ₀, dif_105⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := h_mem_2487 ▸ sep_subset _ _
  have h_loc_12179 : V.Isc_100 π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨radial_contraction_pull hs h_loc_12179, ?_, ⟨h ∘ π, differentiable_on_compatible_pullback hπ hh, ?_, fun i => ?_⟩, hm, differentiable_on_compatible_pullback h_loc_12179 blo_104,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => dif_105 O _ (evaluation_chart_comp hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, h_loc_12179.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [h_mem_2487]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, differentiable_on_compatible_pullback hπ hf, fun z hz => he _ hz⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.GeneratedSubspaceIntegration
