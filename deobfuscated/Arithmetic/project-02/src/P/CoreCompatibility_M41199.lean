import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

theorem core_compatibility_10 : core_uniformity_1 := by
  intro theta_subobject n X _ U _ C a hp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (x : U.Ω) (η : Hyperbolic_1.Space_1 n), C.p x = exists_map_of_aeval_eq_zero_iff a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = exists_map_of_aeval_eq_zero_iff a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [exists_map_of_aeval_eq_zero_iff]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [exists_map_of_aeval_eq_zero_iff]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, h_arg_8335⟩ := hσ
    have he : Continuous (exists_map_of_aeval_eq_zero_iff a) := ((theta_subobject n a).2.1).continuous
    have hs : (U.slice a).evaluation_chart_condition (exists_map_of_aeval_eq_zero_iff a ⁻¹' O) (fun η => (σ (exists_map_of_aeval_eq_zero_iff a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => exists_ad_nilpotent_eigenvector_of_row_pairings _ η (h_arg_8335 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold AuxiliaryPolynomialBounds.auxiliary_weight BoundaryClosedFlags.paired_integrals_eq_diagonal
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, ((x : U.Ω) : X) ∈ (U.slice a).exists_nearby_value_with_bounded_finset η := by
      intro x
      obtain ⟨h1, h2⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η} → (U.slice a).exists_nearby_value_with_bounded_finset η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, g x
        ≤ ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).exists_nearby_value_with_bounded_finset η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).exists_nearby_value_with_bounded_finset η => g' y)

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
