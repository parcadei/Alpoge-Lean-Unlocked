module
public import P.StalkAlgebraOfSpecMap_M23131

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry

public theorem scheme_extension_condition_holds : scheme_extension_condition := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (left_component 𝒩) trivial ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.stalkMap (genericPoint _) =
      𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : base_to_stalk_1 𝒩 z ≫ stalk_to_function_field 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, base_to_stalk_1, stalk_to_function_field, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2
