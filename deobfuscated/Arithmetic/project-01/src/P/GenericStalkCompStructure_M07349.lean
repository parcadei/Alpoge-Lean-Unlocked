module
public import P.WittCoordinateRelations_M53833
public import P.IsNoetherianOfIdealMorphism_M16456

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open CategoryTheory AlgebraicGeometry

private theorem generic_stalk_comp_structure {K : Type} [Field K] (A : AbelianVariety_1 K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.coordinate_field_of_two_families)) := by
  refine ext_of_isAffine ((cancel_mono (Scheme.ΓSpecIso _).hom).1 ?_)
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Scheme.ΓSpecIso_naturality,
    homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact (Iso.hom_inv_id_assoc _ _).symm

public theorem ring_condition_14 : witt_coordinate_ring_condition_1 := by
  intro _ K Ω _ _ A i
  have base : ∀ χ : A.coordinate_field_of_two_families →+* Ω, (Spec.map (CommRingCat.ofHom χ) ≫
      A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (χ.comp (algebraMap K _))) := fun χ => by
    rw [Category.assoc, generic_stalk_comp_structure, ← Spec.map_comp]
    rfl
  refine ⟨fun χ h => ⟨Additive.ofMul (Over.homMk _ (h ▸ base χ)), rfl, fun Q hQ =>
    Additive.toMul.injective (Over.OverMorphism.ext hQ)⟩, fun P χ h => ⟨?_, fun χ' h' => ?_⟩, fun P hP => ?_,
    fun Ω' _ l i' h => ⟨fun P Q e => ?_, fun P χ hP => ?_⟩⟩
  · exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((base χ).symm.trans
      ((congrArg (· ≫ A.toOver.hom) h).symm.trans (Over.w (Additive.toMul P)))))
  · exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 (Eq.trans (Eq.symm h') h)))
  · have e := (SpecToEquivOfLocalRing _ (CommRingCat.of Ω)).symm_apply_apply (Additive.toMul P).left
    generalize hs : SpecToEquivOfLocalRing _ (CommRingCat.of Ω) (Additive.toMul P).left = s at e
    obtain ⟨y, φ, hφ⟩ := s
    obtain rfl : y = genericPoint A.toOver.left :=
      (congrArg Sigma.fst hs).symm.trans (embedding_stabilizer_condition.eq_generic_point_of_mem_nonempty_opens fun O hO => hP O hO (Set.mem_univ _))
    exact ⟨φ.hom, e.symm⟩
  · have : Flat (Spec.map (CommRingCat.ofHom l)) := Flat.SpecMap_iff.2 (RingHom.Flat.of_isField (Field.toIsField Ω) _)
    have : Surjective (Spec.map (CommRingCat.ofHom l)) := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
    have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom l))
    exact Additive.toMul.injective (Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom l))).1
      (congrArg (fun R => (Additive.toMul R).left) e)))
  · change Spec.map (CommRingCat.ofHom l) ≫ (Additive.toMul P).left = _
    rw [hP, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
