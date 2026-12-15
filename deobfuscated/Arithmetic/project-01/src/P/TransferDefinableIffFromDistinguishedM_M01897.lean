import P.BoundedMono_M15703
set_option autoImplicit false

namespace ArithmeticPolynomials_5.C.PolynomialCoefficients_5
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.IntegralPolynomialCoordinates
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : OrthogonalTripotentDecomposition γ τ} {P Q : field_predicate γ}

theorem invariant_differential_eq_zero_iff (h : PadicComplexValuation g p) : expression_bound_condition g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => bounded_rename_of_bounded_1 (bounded_sum_equiv_coeff b _) _, fun Ω _ c => ?_⟩
  simp only [mv_polynomial_family_specialization, aeval_rename_inl_1, e, aeval_sum_eq_zero_iff_coeff, exists_const]
theorem expression_bound_exists_eval_ne_zero [Fintype τ] (h : PadicComplexValuation g p) : expression_bound_condition (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => bounded_mono_3 (by omega) (bounded_sub_succ (bounded_mul_add_bounds (bounded_rename_of_bounded_1 b _) (bounded_one_mv_polynomial_variable _)) (bounded_mono_3 (Nat.zero_le _) bounded_one_1)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, eval_specialize_right, aeval_rename_of_comp_eq (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [mv_polynomial_family_specialization, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem expression_bound_and (h : expression_bound_condition g P) (h' : expression_bound_condition g' Q) : expression_bound_condition (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => bounded_mono_3 (Nat.le_add_right _ _) (bounded_rename_of_bounded_1 (s i) _), fun i => bounded_mono_3 (Nat.le_add_left _ _) (bounded_rename_of_bounded_1 (s' i) _)⟩
  · simp only [e, e', mv_polynomial_family_specialization, Sum.forall, Sum.elim_inl, Sum.elim_inr, paired_bounds_base_change, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem expression_bound_forall_finite [Fintype α] {P : α → field_predicate γ} (h : ∀ i, expression_bound_condition g (P i)) : expression_bound_condition (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => bounded_mono_3 (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (bounded_rename_of_bounded_1 (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, mv_polynomial_family_specialization, Sigma.forall, paired_bounds_base_change, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem map_ex_eq_mul_ad [Fintype α] {P : field_predicate (γ ⊕ α)} (h : expression_bound_condition g P) : expression_bound_condition (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => bounded_mono_3 (Nat.le_add_right _ _) (bounded_rename_of_bounded_1 (s i) _), fun Ω _ c => ?_⟩
  simp only [e, mv_polynomial_family_specialization, aeval_sum_assoc]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem expression_bound_reindex (j : γ → γ') (h : expression_bound_condition g P) : expression_bound_condition g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => bounded_rename_of_bounded_1 (s i) _, fun Ω _ c => ?_⟩
  simp only [e, mv_polynomial_family_specialization, paired_bounds_base_change, Function.comp_id]

theorem transfer_definable_iff_from_distinguished_model : FieldPredicateClosure where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => bounded_mono_3 h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := invariant_differential_eq_zero_iff
  ne := expression_bound_exists_eval_ne_zero
  and := expression_bound_and
  all := expression_bound_forall_finite
  ex := map_ex_eq_mul_ad
  exists_polynomial_lift_with_support := expression_bound_reindex

end ArithmeticPolynomials_5.C.PolynomialCoefficients_5
