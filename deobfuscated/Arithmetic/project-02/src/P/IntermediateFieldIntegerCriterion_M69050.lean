import P.AlgebraicOfLargerCoefficientRing_M65292
import P.DerivationMemAdjoin_M83040
import P.AlgebraicDependenceOverAdjoin_M22005

namespace w_arith.dyadic_derivation_condition

open w_arith.V w_arith.V.SchemeSetting_1 IntermediateFieldMembership

theorem intermediate_field_integer_criterion_3 : auxiliary_core_condition := by
  intro h_le_8086 h_loc_24243 k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : exists_joint_modular_model k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, exists_joint_modular_model k m τ (f i.succ) = g i • exists_joint_modular_model k m τ (f 0) := hgf
  set W : PluriForm_1 k K p m := PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ with hW
  have ten_101 : ∀ y, exists_joint_modular_model k m τ y = y • W := fun _ => rfl
  have h_ne_zero_699 : W ≠ 0 := fun h => h0 (by rw [ten_101, h, smul_zero])
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h => h0 (by rw [ten_101, h, zero_smul])
  have pairing_sub_left : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [ten_101, ten_101, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_ne_zero_699)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases eq_zero_of_rat_mul_integral (fun j => ?_) i
    rw [pairing_sub_left j]
    exact mul_ne_zero (hg.ne_zero j) eq_zero_of_rat_mul_integral
  have h_loc_20021 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [pairing_sub_left i, mul_div_cancel_right₀ _ eq_zero_of_rat_mul_integral]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have dependent_of_height_axioms : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := algebraic_of_larger_coefficient_ring (⊥ : IntermediateField k K) (f i) fun O hO =>
        mem_valuation_subring_of_plane_condition Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_loc_20021]
      exact div_mem (dependent_of_height_axioms _) (dependent_of_height_axioms _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_loc_24243 k K p).1 τ fun h => h_ne_zero_699 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    algebraic_of_larger_coefficient_ring _ (f i) fun O hO =>
      valuation_model_of_local_bounds h_le_8086 h_loc_24243 Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact algebraic_dependence_over_adjoin h_le_8086 τ f hτ hf hfne

end w_arith.dyadic_derivation_condition
