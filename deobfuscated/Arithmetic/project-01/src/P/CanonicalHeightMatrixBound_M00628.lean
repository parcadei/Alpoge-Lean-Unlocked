import P.RationalBoxApproximation_M48317
import P.DetRenameUpdateEqUpdateRow_M31374
set_option autoImplicit false

open Matrix in
theorem CanonicalHeights_1.P.canonical_height_matrix_bound_1 (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (canonical_height_finite_condition : CanonicalHeights_1.height_symmetrization_error_bound) (canonical_height_comparison : CanonicalHeights_1.even_theta_height_comparison) (alg : CanonicalHeights_1.alg_of_size_of_invariant_siegel_quot) : CanonicalHeights_1.arithmetic_geometry_condition_3 := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_loc_19482 y' F' eval_product_coeff_relation N hN
    subst eval_product_coeff_relation
    obtain ⟨f, hf⟩ := CanonicalHeights_1.P.ContinuousDerivative_5.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => h_loc_19482 (N *ᵥ z)) y F.aeval_mem_span_of_quotient_span (CanonicalHeights_1.P.ContinuousDerivative_5.theta_law_pullback F'.aeval_mem_span_of_quotient_span N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, CanonicalHeights_1.P.ContinuousDerivative_5.even_theta_matrix_transform ⟨⟨h_loc_19482, F'.aeval_mem_span_of_quotient_span, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨CanonicalHeights_1.P.ContinuousDerivative_5.even_theta_relations_add s s', CanonicalHeights_1.P.ContinuousDerivative_5.theta_relations_of_base hk canonical_height_finite_condition canonical_height_comparison B s s'⟩
