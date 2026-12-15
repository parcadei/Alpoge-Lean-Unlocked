module
public import P.DirectionalValuationBoundOfTop_M00119

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
open CategoryTheory AlgebraicGeometry

private lemma coordinate_point_comp_structure_map {L : Type} [Field L] (A : AbelianVariety_1 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.coordinate_field_of_two_families)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.coordinate_field_of_two_families)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem geometric_valuation_condition_6 : exists_generic_point_lift_to_valuation_ring := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.coordinate_field_of_two_families).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.coordinate_field_of_two_families, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [coordinate_point_comp_structure_map, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
