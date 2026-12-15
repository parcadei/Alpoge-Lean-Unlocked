import P.ThetaLatticeTranslationEqPhaseMul_M47868

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open ComplexArithmetic.K NumberFieldEmbeddings_1 Matrix Complex MvPolynomial w_arith.AbelianHeights_1 theta_transformation_of_symplectic_affine_map

theorem polynomial_height_bound_holds : theta_transformation_of_symplectic_affine_map := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := symplectic_affine_phase_relation T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : rank_condition_space g M → rank_condition_space g M := fun e =>
    ⟨s.map e.1, (valuation_congruence_iff hM h₂ _).2 (heven _ ((valuation_congruence_iff hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ h_mem_2487 hW h => ?_⟩
  obtain ⟨A, dif_105, hA⟩ := h.2.1
  exact ⟨A, dif_105, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact theta_value_transform_1 hs h h_mem_2487 hW b,
    fun e j => theta_partial_transform hs h h_mem_2487 hW hA e j,
    fun c P => theta_product_transform h_mem_2487 hW c (s.map c.1, s.map c.2) A _ (theta_function_transform_1 hs h h_mem_2487 hW hA c) P⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion
