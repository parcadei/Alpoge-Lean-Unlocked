import P.Bounded_M82706
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry SmoothCurve_1

namespace dedekind_field_condition_holds_16

lemma as_ideal_spec_map {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end dedekind_field_condition_holds_16

open dedekind_field_condition_holds_16 in
theorem dedekind_field_condition_holds_16 : dedekind_field_condition_64 := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, wed_100, huv, hz, hX⟩
    have h_loc_11508 : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, h_mem_2367, h_le_7925⟩ := exists_isAffineOpen_mem_and_subset h_loc_11508
    have hWU : W ≤ u ⁻¹ᵁ U := h_le_7925
    let signed_trivariate_family : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let coordinate_function_1 : CommRingCat.of (principal_algebra b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have h_mem_2323 : Spec.map coordinate_function_1 = hW.fromSpec ≫ v := Spec.map_preimage _
    have h_mem_55 : Spec.map signed_trivariate_family ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let relation_scale : W := ⟨z, h_mem_2367⟩
    let ad_mul_vec_decomposition : Spec Γ(Y, W) := hW.primeIdealOf relation_scale
    have hpW : hW.fromSpec ad_mul_vec_decomposition = z := hW.fromSpec_primeIdealOf relation_scale
    have e1 : Spec.map signed_trivariate_family ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, h_mem_55, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (signed_trivariate_family.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (coordinate_function_1.hom.comp (algebraMap A (principal_algebra b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, h_mem_2323, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map signed_trivariate_family ad_mul_vec_decomposition = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, h_mem_55, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map coordinate_function_1 ad_mul_vec_decomposition := by
      rw [h_mem_2323, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, signed_trivariate_family.hom, coordinate_function_1.hom, ad_mul_vec_decomposition.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := wed_100
      have : Etale (Spec.map coordinate_function_1) := by rw [h_mem_2323]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (as_ideal_spec_map signed_trivariate_family ad_mul_vec_decomposition).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := as_ideal_spec_map coordinate_function_1 ad_mul_vec_decomposition
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, signed_trivariate_family, coordinate_function_1, q', hu, wed_100, huv, hq', hcomap, hX⟩
    let adjoint_conjugate_bracket_coordinates : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have h_loc_20426 : adjoint_conjugate_bracket_coordinates.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec signed_trivariate_family ≫ hU.fromSpec, spec coordinate_function_1, adjoint_conjugate_bracket_coordinates, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec signed_trivariate_family) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr wed_100
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec signed_trivariate_family adjoint_conjugate_bracket_coordinates = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, as_ideal_spec_map, h_loc_20426]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, as_ideal_spec_map, h_loc_20426]
      exact hX j

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
