module
public import P.DominantOfInjective_M80619

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry

public theorem field_ring_extension : scheme_chart_condition := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := affine_tangent_morphism 𝒩
  haveI := dominant_of_injective 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [generic_germ_map] at ht
  have h1 : 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top U (h1.trans (map_zero _).symm), map_zero]

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2
