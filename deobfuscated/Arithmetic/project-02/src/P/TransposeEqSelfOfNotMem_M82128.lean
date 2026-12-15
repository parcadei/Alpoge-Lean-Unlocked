import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open _root_.w_arith.PolynomialLinearAlgebra_1.Order _root_.w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Equiv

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

omit [Fintype V] in
private lemma transpose_eq_self_of_not_mem {e : Sym2 V} {x : V} (hx : x ∉ e) : flat_condition_transpose e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma transpose_eq_one_of_diag {e : Sym2 V} (h : e.IsDiag) : flat_condition_transpose e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma diag_of_transpose_eq_one {e : Sym2 V} (h : flat_condition_transpose e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma diag_eq_pair_of_mem {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma edge_eq_of_transpose_eq (hC : polynomial_atlas_index_condition) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : flat_condition_transpose e' = flat_condition_transpose e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma conjugate_gen_fixes (hW : finite_norm_bound_2) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.DirectionalValuationData (d + 2)) (k : Fin (d + 2)) (hx : flat_condition_transpose (η k) (paired_branch_step η v c⁻¹) = paired_branch_step η v c⁻¹) :
    paired_branch_step η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.DirectionalValuationData (d + 2)), paired_branch_step η w (x * y) = paired_branch_step η (paired_branch_step η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma projection_conjugate_gen_eq_one (hW : finite_norm_bound_2) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.DirectionalValuationData (d + 2)) (k : Fin (d + 2)) (hx : paired_branch_step η v c⁻¹ ∉ η k) :
    exists_real_invertible_intertwiner η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.DirectionalValuationData (d + 2)),
      exists_real_invertible_intertwiner η w (x * y) = exists_real_invertible_intertwiner η w x * exists_real_invertible_intertwiner η (paired_branch_step η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have h_loc_13220 : ∀ w (x y : Order.DirectionalValuationData (d + 2)), paired_branch_step η w (x * y) = paired_branch_step η (paired_branch_step η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (paired_branch_step η v c⁻¹)).2.2.2.1 k
  have h1 : exists_real_invertible_intertwiner η (paired_branch_step η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    transpose_eq_self_of_not_mem hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem finite_index_bound_8 : effective_bound_condition_5 := by
  intro differential_membership_iff d V _ _ ε π φ ε' hφ h_loc_13220 h_loc_3526
  have hW := differential_membership_iff.compatibility_condition_15
  have hC := differential_membership_iff.number_field_abs_val_condition_1
  have h_loc_16811 := differential_membership_iff.finite_index_condition_8
  have hSC := differential_membership_iff.structural_condition_18
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', CompatibleReductionLift π ψ ∧ PrescribedLocalFactors ψ ε ε'' := by
    refine differential_membership_iff.finite_coordinate_condition_6 (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, h_loc_3012⟩
      obtain ⟨σ, hσ⟩ := (h_loc_16811 (d + 2) a b).1 hab
      have eva_108 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (flat_condition_transpose (ε'' a))),
        ((h_loc_16811 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' h_loc_3012).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne eva_108.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, h_loc_3012⟩ := key π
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
  suffices h_le_937 : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using h_le_937 (π⁻¹ k)
    rw [this]
    exact h_loc_3012
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact edge_eq_of_transpose_eq hC hnd (h_loc_17759 _)
  have h_loc_135 : (ε' (π i)).IsDiag := by
    by_contra h
    rw [edge_eq_of_transpose_eq hC h (h_loc_17759 _).symm] at hnd
    exact h hnd
  obtain ⟨c, h_loc_2392⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply diag_of_transpose_eq_one
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (h_loc_3012.2 v (gen i)).1, h_loc_2392]
    refine conjugate_gen_fixes hW ε'' v c (π i) ?_
    rw [transpose_eq_one_of_diag hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := h_loc_3526 i hdi w hwi
  have hgen : gen i ≠ (1 : Order.DirectionalValuationData (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : exists_real_invertible_intertwiner ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((h_loc_3012.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : paired_branch_step ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (h_loc_2392 ▸ projection_conjugate_gen_eq_one hW ε'' w c (π i) hx)
  have hx' : paired_branch_step ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← h_loc_5964]
    by_contra hx
    exact h' (h_loc_2392 ▸ projection_conjugate_gen_eq_one hW ε' w c (π i) hx)
  rw [diag_eq_pair_of_mem hnd hx'', diag_eq_pair_of_mem h_loc_135 hx']

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
