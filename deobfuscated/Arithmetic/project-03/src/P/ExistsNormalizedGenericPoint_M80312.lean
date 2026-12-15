import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace field_power_condition_holds

open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

def torus_algebra_base_change_equiv (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    AddMonoidAlgebra K (Fin r → ℤ) ≃ₐc[K] K ⊗[k] AddMonoidAlgebra k (Fin r → ℤ) := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let ψ : AddMonoidAlgebra K (Fin r → ℤ) ≃ₐ[K] K ⊗[k] A :=
    (AddMonoidAlgebra.scalarTensorEquiv k K).symm
  have hψ : ∀ m, ψ.toAlgHom (AddMonoidAlgebra.single m 1) =
      (1 : K) ⊗ₜ AddMonoidAlgebra.single m 1 :=
    fun m => AddMonoidAlgebra.scalarTensorEquiv_symm_single m 1
  refine BialgEquiv.ofAlgEquiv ψ ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, hψ]
      simp only [Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul]
      erw [AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      simp
    · exact Subsingleton.elim _ _
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ]
      simp only [Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul]
      erw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
      simp [hψ]
    · exact Subsingleton.elim _ _
def torus_base_change_iso (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    stable_under_base_changed_endomorphism (algebraMap k K) (affine_group_element k r) ≅ affine_group_element K r := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let e1 := (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).asOver (Spec (.of K))
  haveI : IsMonHom e1.hom := inferInstanceAs
    (IsMonHom ((pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).hom.asOver (Spec (.of K))))
  let FreeGradedGenerators := Mon.mkIso' e1
  let M2 := (bialgSpec (.of K)).mapIso (CommBialgCat.isoMk (torus_algebra_base_change_equiv k K r)).op
  exact (Grp.fullyFaithfulForget₂Mon _).preimageIso (FreeGradedGenerators ≪≫ M2)

abbrev exi_109 (k : Type) [Field k] : AbelianVariety_1 k where
  toOver := 𝟙_ (Over (Spec (.of k)))
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 _))
  integral := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have h' : IsPullback fst snd (𝟙 _) y := h
    have : IsIso snd := h'.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd).base (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion snd

theorem algebra_condition_standard_model (k : Type) [Field k] (r : ℕ) : affine_group_height_predicate (affine_group_element k r) :=
  ⟨r, ⟨torus_base_change_iso k (AlgebraicClosure k) r⟩⟩

theorem split_torus_arithmetic_condition (k : Type) [Field k] (r : ℕ) : affine_group_height_condition_1 (affine_group_element k r) := by
  refine ⟨affine_group_element k r, exi_109 k, 𝟙 _, Grp.homMk (toUnit (affine_group_element k r).X),
    algebra_condition_standard_model k r, ?_, ?_⟩
  · refine ⟨fun y => ?_⟩
    have : Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Fin r → ℤ))) := inferInstance
    obtain ⟨x⟩ := this
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact ⟨x, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
  · have h : η[(exi_109 k).toOver] = 𝟙 _ := toUnit_unique _ _
    have : IsIso η[(exi_109 k).toOver] := by rw [h]; infer_instance
    have : IsIso (𝟙 (affine_group_element k r) : affine_group_element k r ⟶ affine_group_element k r).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_horiz_isIso ⟨toUnit_unique _ _⟩

theorem abelian_variety_arithmetic_condition (k : Type) [Field k] (B : AbelianVariety_1 k) :
    affine_group_height_condition_1 (.mk B.toOver) := by
  refine ⟨affine_group_element k 0, B, Grp.homMk (toUnit (affine_group_element k 0).X ≫ η[B.toOver]), 𝟙 _,
    algebra_condition_standard_model k 0, ?_, ?_⟩
  · change AlgebraicGeometry.Surjective (𝟙 _)
    infer_instance
  · have hb : Bijective (algebraMap k (AddMonoidAlgebra k (Fin 0 → ℤ))) := by
      refine ⟨(algebraMap k _).injective, fun x => ⟨x.coeff 0, ?_⟩⟩
      ext1
      refine Finsupp.ext fun m => ?_
      obtain rfl : m = 0 := Subsingleton.elim _ _
      simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]
    let e : k ≃+* AddMonoidAlgebra k (Fin 0 → ℤ) := RingEquiv.ofBijective _ hb
    have h1 : IsIso ((Over.forget _).map (toUnit (affine_group_element k 0).X)) := by
      change IsIso (Spec.map e.toCommRingCatIso.hom)
      infer_instance
    have : IsIso (toUnit (affine_group_element k 0).X) := isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso (𝟙 (Grp.mk B.toOver) : Grp.mk B.toOver ⟶ Grp.mk B.toOver).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_vert_isIso ⟨by simp⟩

end field_power_condition_holds

theorem field_power_condition_holds : CMFieldProperties_1 := by
  intro k _
  exact ⟨field_power_condition_holds.split_torus_arithmetic_condition k, field_power_condition_holds.abelian_variety_arithmetic_condition k⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
