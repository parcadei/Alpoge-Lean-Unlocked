module
public import P.FieldRingCriterion_M14524

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open CategoryTheory AlgebraicGeometry

private lemma coordinate_point_comp_structure_map {L : Type} [Field L] (A : AbelianVariety_1 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.coordinate_field_of_two_families)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.coordinate_field_of_two_families)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuation_property : exists_local_ring_le_valuation_subring := by
  intro L R _ _ _ _ _ _ _ _ A 𝒩 hP O hO
  have hV : ValuativeCriterion.Existence 𝒩.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) 𝒩.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : R →+* O := ((algebraMap L A.coordinate_field_of_two_families).comp (algebraMap R L)).codRestrict O hO
  let Q : ValuativeCommSq 𝒩.hom :=
    { R := O, K := A.coordinate_field_of_two_families, i₁ := A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top,
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, coordinate_point_comp_structure_map]
        simp only [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨l⟩ := (hV Q).exists_lift
  obtain ⟨z, hz⟩ := equivariant_family_dedekind_prime_condition.field_ring_criterion_1 L R A 𝒩 O O.subtype l.l l.fac_left
  exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end w_arith.AbelianHeights_1.Neron_1
