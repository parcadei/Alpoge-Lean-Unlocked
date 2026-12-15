import P.CardLePowOfBinaryMapHeightBound_M41485
import P.BoundedAlgebraicEncoding_M14126
import P.FieldConditionOfIntegral_M40658

namespace shafarevich_finiteness_3

open CategoryTheory NumberField IntermediateField Eff_100 NumberFieldEmbeddings_1

theorem isomorphic_of_group_iso {K : Ground_1} {A B : AbelianVariety_1 K} (f : A.toGrp ≅ B.toGrp) :
    Isomorphic_1 A.to_abelian_variety_2 B.to_abelian_variety_2 :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem field_condition_of_integral_1 {L b} (h : bounded_field_list_1 L b) : bounded_algebraic_encoding L b := by
  refine ⟨field_condition_of_integral h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : AbelianVariety_1 ℚ⟮α⟯} : CompatiblePolynomialPresentation x A ↔ NumberFieldEmbeddings_1.CompatiblePolynomialPresentation x A.to_abelian_variety_2 :=
    and_congr_right' (and_congr_right' box_cone_iff_affine_ratio_cover)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (isomorphic_of_group_iso f)⟩

theorem computable_bound_of_number_field_embeddings (h : NumberFieldEmbeddings_1.number_field_extension_condition_138) : number_field_extension_condition_138 := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, field_condition_of_integral_1 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => field_condition_of_integral_1 (h.2 b)⟩

end shafarevich_finiteness_3
