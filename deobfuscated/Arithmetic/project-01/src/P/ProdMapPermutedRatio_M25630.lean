import P.RationalBoxApproximation_M48317
import P.DetRenameUpdateEqUpdateRow_M31374
set_option autoImplicit false

theorem CanonicalHeights_1.P.prod_map_permuted_ratio : CanonicalHeights_1.intermediate_field_valuation_condition_22 := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_loc_19482 y' F' eval_product_coeff_relation
  subst eval_product_coeff_relation
  obtain ⟨Φ, hΦ⟩ := CanonicalHeights_1.P.ContinuousDerivative_5.split g g'
  obtain ⟨H₂, s⟩ := CanonicalHeights_1.P.ContinuousDerivative_5.lattice_matrix_compatibility Φ (⟨⟨ϑ, F.aeval_mem_span_of_quotient_span, F.ne, F.val⟩⟩ : CanonicalHeights_1.DerivationEmbeddingInvariance e' Λ u H y)
    (⟨⟨h_loc_19482, F'.aeval_mem_span_of_quotient_span, F'.ne, F'.val⟩⟩ : CanonicalHeights_1.DerivationEmbeddingInvariance e' Λ' u' H' y')
  refine ⟨_, _, H₂, CanonicalHeights_1.P.ContinuousDerivative_5.lattice_frame_transformation Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [CanonicalHeights_1.P.ContinuousDerivative_5.mem_frame_preimage_iff, hΦ]
  · rw [CanonicalHeights_1.P.ContinuousDerivative_5.mem_pullback_product, hΦ]
