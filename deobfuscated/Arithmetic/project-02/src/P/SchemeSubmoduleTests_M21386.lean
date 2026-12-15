import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry witt_homogeneous_certificate SchemeFamilyOverRationals

theorem scheme_submodule_tests : submodule_generation_bound := by
  intro _ L Ω _ _ ψ
  refine ⟨Flat.epi_of_flat_of_surjective _, fun X _ q h => ?_⟩
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => ψ.injective (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let φ := (Scheme.stalkClosedPointTo q).hom.codRestrict ψ.range fun a => h ⟨_, a, rfl, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp φ)) ≫ X.fromSpecStalk _, ?_⟩
  refine .trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk q)
  rw [← Spec.map_comp_assoc]
  congr 2
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (φ a))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
