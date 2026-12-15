import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace nnreal_log_of_data
open CategoryTheory AlgebraicGeometry

lemma generic_point_morphism_image (Y : Scheme.{0}) [IsIntegral Y] : combine_projector_height_bounds (generic_point_morphism Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

lemma is_unit_at_algebra_map_iff {X : Scheme.{0}} [IsIntegral X] (y : X) (a : X.presheaf.stalk y) :
    is_unit_at y (algebraMap _ X.functionField a) ↔ IsUnit a := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  constructor
  · rintro ⟨h0, -, hb⟩
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp hb
    refine isUnit_iff_exists_inv'.mpr ⟨b, hinj ?_⟩
    rw [map_mul, hb, map_one, inv_mul_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    have h1 : algebraMap _ X.functionField (↑u⁻¹ : X.presheaf.stalk y) *
        algebraMap _ X.functionField (u : X.presheaf.stalk y) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨right_ne_zero_of_mul_eq_one h1,
      RingHom.mem_range.mpr ⟨_, rfl⟩,
      RingHom.mem_range.mpr ⟨(↑u⁻¹ : X.presheaf.stalk y), ?_⟩⟩
    exact eq_inv_of_mul_eq_one_left h1

lemma rational_function_value_comp_of_stalk {Y X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (i : Y ⟶ X)
    (p : Spec (.of L) ⟶ Y) (z : Y) (h : combine_projector_height_bounds p ⤳ z) (a : X.presheaf.stalk (i z)) :
    has_rational_function_value (p ≫ i) (algebraMap _ X.functionField a)
      (Scheme.stalkClosedPointTo p (Y.presheaf.stalkSpecializes h (i.stalkMap z a))) := by
  refine ⟨X.presheaf.stalkSpecializes (i.base.hom.map_specializes h) a, ?_, ?_⟩
  · simp only [RingHom.algebraMap_toAlgebra]
    exact DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp X.presheaf _ _)) a
  · rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (Scheme.stalkClosedPointTo p).hom
      (Scheme.Hom.stalkSpecializes_stalkMap_apply i _ z h a)

lemma generic_stalk_specialization_eq_algebra_map {Y : Scheme.{0}} [IsIntegral Y] (z : Y) (h : combine_projector_height_bounds (generic_point_morphism Y) ⤳ z)
    (b : Y.presheaf.stalk z) :
    Scheme.stalkClosedPointTo (generic_point_morphism Y) (Y.presheaf.stalkSpecializes h b) =
      algebraMap _ Y.functionField b := by
  simp only [generic_point_morphism, Scheme.stalkClosedPointTo_fromSpecStalk,
    TopCat.Presheaf.stalkCongr_hom, RingHom.algebraMap_toAlgebra]
  exact DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _)) b

end nnreal_log_of_data

theorem nnreal_log_of_data : absolute_value_valuation_agreement := by
  intro _ _ _ Y X _ _ i
  have hη : combine_projector_height_bounds (generic_point_morphism Y) = genericPoint Y := nnreal_log_of_data.generic_point_morphism_image Y
  refine ⟨?_, ?_⟩
  · show i (combine_projector_height_bounds (generic_point_morphism Y)) = _
    rw [hη]
  · intro z f hf
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hf
    have hz : combine_projector_height_bounds (generic_point_morphism Y) ⤳ z := hη ▸ (genericPoint_spec Y).specializes trivial
    refine ⟨algebraMap _ Y.functionField (i.stalkMap z a), ?_, RingHom.mem_range.mpr ⟨_, rfl⟩,
      ?_, ?_⟩
    · have := nnreal_log_of_data.rational_function_value_comp_of_stalk i (generic_point_morphism Y) z hz a
      rwa [nnreal_log_of_data.generic_stalk_specialization_eq_algebra_map] at this
    · rw [nnreal_log_of_data.is_unit_at_algebra_map_iff, nnreal_log_of_data.is_unit_at_algebra_map_iff]
      exact isUnit_map_iff (i.stalkMap z).hom a
    · intro L _ p c hp
      subst hp
      constructor
      · rintro ⟨a', ha', rfl⟩
        have := IsFractionRing.injective (X.presheaf.stalk (i (combine_projector_height_bounds p))) X.functionField ha'
        subst this
        refine ⟨i.stalkMap _ a', rfl, ?_⟩
        rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]
        rfl
      · rintro ⟨b', hb', rfl⟩
        have := IsFractionRing.injective (Y.presheaf.stalk (combine_projector_height_bounds p)) Y.functionField hb'
        subst this
        exact ⟨a, rfl, by rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]; rfl⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
