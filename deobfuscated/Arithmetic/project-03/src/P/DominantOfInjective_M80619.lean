module
public import P.StalkAlgebraOfSpecMap_M23131

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L} (𝒩 : SmoothSeparatedModel A R)

theorem generic_germ_map {z : 𝒩.left} (h : left_component 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (stalk_to_function_field 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ stalk_to_function_field 𝒩 h = 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U ≫
      A.toOver.left.presheaf.germ (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [stalk_to_function_field]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem affine_tangent_morphism : IsAffineHom 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem dominant_of_injective [IsDomain R] (h_loc_8440 : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ h_loc_8440)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2
