module
public import P.DominantOfInjective_M80619

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry Limits

public theorem scheme_model_condition : function_field_fraction_of_stalk := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := affine_tangent_morphism 𝒩
  have h_loc_8440 := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, h_loc_11508, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen h_loc_11508⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let definable_relation_of_terms : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have h_loc_15786 : IsPushout definable_relation_of_terms (CommRingCat.ofHom (algebraMap R L)) (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [definable_relation_of_terms])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := definable_relation_of_terms.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (definable_relation_of_terms ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) h_loc_15786.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp h_loc_15786
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.coordinate_field_of_two_families
  let j := (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (stalk_to_function_field 𝒩 h).hom (𝒩.left.presheaf.germ U z h_loc_11508 s) = ι (j s) :=
    generic_germ_map 𝒩 h U h_loc_11508 s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) h_loc_15786.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp h_loc_8440 _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, map_tensor_action_1⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨exi_122, combine_algebra_blocks⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨bounded_relation_complexity_of_section_coordinate, hra, parabolic_automorphism_of_scale⟩ := Submonoid.mem_map.mp map_tensor_action_1.2
  obtain ⟨norm_leading_coeff_mul_le, computability_principle_3, hmb⟩ := Submonoid.mem_map.mp combine_algebra_blocks.2
  have ha' : j a0 = a * j map_tensor_action_1 := ha.symm
  have hb' : j exi_122 = b * j combine_algebra_blocks := hb.symm
  have analytic_polynomial_condition_of_special_linear : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z h_loc_11508 (a0 * combine_algebra_blocks), 𝒩.left.presheaf.germ U z h_loc_11508 (exi_122 * map_tensor_action_1), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← parabolic_automorphism_of_scale, ← hmb]
    exact mul_ne_zero (mul_ne_zero analytic_polynomial_condition_of_special_linear (hunit norm_leading_coeff_mul_le computability_principle_3)) (hunit bounded_relation_complexity_of_section_coordinate hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2
