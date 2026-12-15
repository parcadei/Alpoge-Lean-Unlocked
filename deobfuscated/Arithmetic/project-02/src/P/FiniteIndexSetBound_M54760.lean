import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open _root_.w_arith.PolynomialLinearAlgebra_1.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma paired_branch_step_independent (hW : finite_norm_bound_2) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.DirectionalValuationData (d + 2)))
    (h : ∀ v i, paired_branch_step ε v (φ (gen i)) = paired_branch_step ε' v (φ (gen i))) (v : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v g = paired_branch_step ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.DirectionalValuationData (d + 2)),
      paired_branch_step η w (x * y) = paired_branch_step η (paired_branch_step η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have bounded_field_representation_one : ∀ (η : Fin (d + 2) → Sym2 V) w, paired_branch_step η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, bounded_field_representation_one, bounded_field_representation_one]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc paired_branch_step ε v (φ x)⁻¹ = paired_branch_step ε' (paired_branch_step ε' (paired_branch_step ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, bounded_field_representation_one]
      _ = paired_branch_step ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, bounded_field_representation_one]

theorem finite_index_set_bound_1 : edge_condition := by
  intro h_loc_16811 h_loc_10636 hW hC hSC d V _ _ ε π φ ε' hφ hε h_loc_13220
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', CompatibleReductionLift π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      PrescribedLocalFactors ψ ε ε'' := by
    refine h_loc_10636 (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, h_loc_3012⟩
      obtain ⟨σ, hσ⟩ := (h_loc_16811 (d + 2) a b).1 hab
      have eva_108 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (flat_condition_transpose (ε'' a))),
        ((h_loc_16811 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (flat_condition_transpose (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' h_loc_3012).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne eva_108.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, h_loc_3012⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_loc_5964 : ∀ v g, paired_branch_step ε' v g = paired_branch_step ε'' v g := by
    refine paired_branch_step_independent hW φ fun v i => ?_
    rw [h_loc_13220 v i, (h_loc_3012.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_loc_17759 : ∀ i, flat_condition_transpose (ε' i) = flat_condition_transpose (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_loc_5964]
  rw [(hC d V ε'').2.2 ε' hnd h_loc_17759]
  exact h_loc_3012

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
