import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace scheme_field_property_1
open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] [IsIntegral X] [IsIntegral Y]

def function_field_iso : Y.functionField ≅ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm ≪≫
    asIso (f.stalkMap (genericPoint X))

theorem stalk_map_specializes (y : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) ≫ (function_field_iso f).hom =
      f.stalkMap y ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap]
  simp only [function_field_iso, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp_assoc ..

theorem function_field_map_stalk (y : X) (s : Y.presheaf.stalk (f y)) :
    (function_field_iso f).hom (algebraMap (Y.presheaf.stalk (f y)) Y.functionField s) =
      algebraMap (X.presheaf.stalk y) X.functionField (f.stalkMap y s) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (stalk_map_specializes f y)) s

theorem generic_germ_naturality :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ (function_field_iso f).hom =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  simp only [function_field_iso, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

end scheme_field_property_1

theorem scheme_field_property_1 : field_normality_condition := by
  intro hb F _ C O _ 𝒳 t i hs hp
  obtain ⟨hi, hX, -⟩ := hb.valuation_geometry F C O 𝒳 t i hs hp
  have := hX
  have := hi
  refine ⟨hX, (scheme_field_property_1.function_field_iso i).commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro a
    have h1 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (scheme_field_property_1.generic_germ_naturality i))
      (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a))
    have e1 := DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (congrArg AlgebraicGeometry.Scheme.Hom.appTop hp.w))
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)
    have e2 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom O.subtype))) a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h1 e1 e2
    have h2 : i.appTop (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)) =
        C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv (a : F)) := by
      exact e1.trans
        (congrArg (fun z => (AlgebraicGeometry.Scheme.Hom.appTop C.hom).hom z) e2.symm)
    show (scheme_field_property_1.function_field_iso i).hom (constants_1 t a) = constants_1 C.hom (a : F)
    simp only [constants_1, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [h1, h2]
  · intro y
    ext g
    simp only [localRing_1, Set.mem_image, SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨i.stalkMap y s, (scheme_field_property_1.function_field_map_stalk i y s).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s', rfl⟩ :=
        (CategoryTheory.asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
      exact ⟨_, ⟨s', rfl⟩, scheme_field_property_1.function_field_map_stalk i y s'⟩

end w_arith.SmoothCurve_1
