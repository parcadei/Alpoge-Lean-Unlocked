module
public import P.PolynomialBoundCondition_M10082

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct

theorem polynomial_algebra_condition_4 : polynomial_integrability_property := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] exists_chart_for_parameter_fiber B y c ≃ₐ[B] L ⊗[A] exists_chart_for_parameter_fiber A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have h_loc_12721 : f.symm ⟨_, div_coordinate_mem_chart_1 y a c⟩ = (1 : B) ⊗ₜ ⟨_, div_coordinate_mem_chart_1 y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, div_coordinate_mem_chart_1 y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, div_coordinate_mem_chart_1 y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, h_loc_12721]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : exists_chart_for_parameter_fiber A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
