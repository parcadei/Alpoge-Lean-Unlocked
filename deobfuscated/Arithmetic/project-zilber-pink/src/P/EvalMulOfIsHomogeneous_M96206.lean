import P.NumberFieldRelationCondition_M35649

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.special_linear_polynomial_differential_condition
open finite_scale_index MvPolynomial
theorem eval_mul_of_is_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {e : ℕ} (h : P.IsHomogeneous e) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ e * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m u => ?_
  rw [← h (mem_support_iff.1 u), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]
theorem polynomial_differential_property : differential_polynomial_condition_26 := fun intermediate_valuation_condition_holds_2 D κ _ r θ θ' Θ k l a c Y w ω ⟨⟨_, _, e⟩, ⟨x, hx⟩, ir⟩ d => by
  have exists_subst_hom_preserving_constant : Y ⊆ D.X := fun y u => (e.le u).1
  obtain ⟨n, t, e, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := c.inv x (exists_subst_hom_preserving_constant hx)
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  have v : ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ eval (θ y) (aeval (fun i => a (i, j)) (P t)) = (s * Θ y j ^ l) ^ e * eval (Θ y) (P t) := fun y u =>
    (c.par y u).imp fun s q => ⟨q.1, by
      rw [← eval_mul_of_is_homogeneous (p1 t), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      refine (comp_aeval_apply _ (aeval (θ y)) _).trans (congrArg (aeval · (P t)) (funext fun i => (congrFun q.2 (i, j)).trans ?_))
      simp only [Pi.smul_apply, smul_eq_mul]
      ring⟩
  refine ⟨exists_ring_maps_with_nilpotent_images 2 (r + w + e + 16) * (ω + 1) ^ (r + w + e + 16), fun g => ?_⟩
  obtain ⟨Q, q0, ⟨⟨i, rel_index_eq_map_mul_ker, bracket_quadratic_form_le⟩, -⟩, definable_formula_exists_arrays⟩ := intermediate_valuation_condition_holds_2 _ _ Unit Θ ⊤ ⊤ w ω e (r + w + e + 16) Y (fun _ i => P (g i)) le_rfl
    (by rw [IntermediateField.relrank_self]; exact Nat.one_le_cast.2 (by omega)) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by omega) (by omega) (by omega) d fun _ i => ⟨p1 _, fun _ => trivial⟩
  refine ⟨Q, q0, ⟨⟨i, rel_index_eq_map_mul_ker, bracket_quadratic_form_le⟩, fun _ => trivial⟩, fun y u => ?_⟩
  obtain z | z := ir _ _ ⟨{fun y => eval (θ y) (rename g Q)}, Set.singleton_subset_iff.2 ⟨i, _, bracket_quadratic_form_le.rename_isHomogeneous, fun _ => trivial, rfl⟩, rfl⟩
    ⟨{fun y => eval (θ y) (aeval (fun i => a (i, j)) (P t))}, Set.singleton_subset_iff.2 ⟨_, _, (p1 t).aeval _ fun i => c.hom.2 (i, j),
      fun _ => trivial, rfl⟩, rfl⟩ fun y u => (ne_or_eq (eval (Θ y) (P t)) 0).imp (fun o => ⟨exists_subst_hom_preserving_constant u, fun f m => m ▸ by
        have := (eval_mul_of_is_homogeneous bracket_quadratic_form_le (eval (Θ y) (P t)) (θ y ∘ g)).symm.trans ((congrArg (eval · Q) (funext fun i => (mul_comm _ _).trans
          ((projection_eq_of_bracket_eq_zero y (exists_subst_hom_preserving_constant u)).1 (g i)))).trans ((eval_mul_of_is_homogeneous bracket_quadratic_form_le (θ y t) _).trans (mul_eq_zero_of_right _ (definable_formula_exists_arrays y u ()))))
        exact (eval_rename g _ Q).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ o))⟩)
      fun o => ⟨exists_subst_hom_preserving_constant u, fun f m => m ▸ (v y (exists_subst_hom_preserving_constant u)).elim fun s q => q.2.trans (mul_eq_zero_of_right _ o)⟩
  · exact (eval_rename g _ Q).symm.trans ((z u).2 _ rfl)
  obtain ⟨s, s0, q⟩ := v x (exists_subst_hom_preserving_constant hx)
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ n))) p2 (q.symm.trans ((z hx).2 _ rfl))).elim

end PolynomialMethods.IntegralExtensionTheory.special_linear_polynomial_differential_condition
