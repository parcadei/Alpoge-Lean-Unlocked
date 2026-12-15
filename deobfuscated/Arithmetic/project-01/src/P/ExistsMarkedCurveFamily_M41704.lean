module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def base_abelian_variety (L : Type) [Field L] : AbelianVariety_1 L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def smooth_separated_model (L R : Type) [Field L] [CommRing R] [Algebra R L] : SmoothSeparatedModel (base_abelian_variety L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  quasi_compact := inferInstance
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem exists_marked_curve_family : EquivariantVectorCovectorFamily := fun L R _ _ _ => by
  refine ⟨_, smooth_separated_model L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end w_arith.AbelianHeights_1.Neron_1
