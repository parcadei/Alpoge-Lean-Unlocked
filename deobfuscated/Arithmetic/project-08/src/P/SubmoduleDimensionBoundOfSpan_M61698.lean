module

public import P.MaskedCoefficientBounds_M15760

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : MonomialParameters}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData} {c : J → Option (Bool × Fin τ) → F}

def PermutationTripleEncoding.fin_100 (C : PermutationTripleEncoding π) (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (r : J × Bool) (μ : weighted_index_family (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), algebraic_independent_of_adjoin_eq_top (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def PermutationTripleEncoding.pair_height_data (C : PermutationTripleEncoding π) (A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData) (α : J × EvenHeightInequalities (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : DifferentialHeightData :=
  ∑ μ, (algebraic_independent_of_adjoin_eq_top (C.fin_100 α r μ) * if C.bool_pair_map r = r then 1 else algebraic_independent_of_adjoin_eq_top (C.fin_100 α (C.bool_pair_map r) μ)) * C.field_range_le_of_ratios_generate A X r μ
def submodule_dimension_bound_of_span (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_residual_independence_mul_eq (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (x) :
    ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) =
      algebraic_independent_of_adjoin_eq_top (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.SubmoduleLimitModel, C.pair_height_data A α (mul_vec_mem_ideal x v) r := by
  rw [sum_field_realizations e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [PermutationTripleEncoding.pair_height_data, ← sum_pi_prod_eq_prod_sum, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.fin_100 α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, PermutationTripleEncoding.height_estimate_of_quartic_duplication, relation_generator_left_value, residual_weight_eq e₁ e₂ e₃ hk, PermutationTripleEncoding.fin_100]
  rw [indicator_congr split, indicator_and_1, ← prod_indicator_eq_indicator_forall fun p => C.fin_100 α p (μ (C.rep p)), prod_pair C.conjugate_dual_list_criterion]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_bool_pair_map, C.rep_val]; congr)

lemma selected_pair_none_eq_one (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {r : J × Bool} (n : C.bool_pair_map r ≠ r) (b : Bool) :
    c (cond b (C.bool_pair_map r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.bool_pair_fixed_iff r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × EvenHeightInequalities (Bool ⊕ R) → F} {r : J × Bool}

lemma pair_height_cut_out_weight_zero (C : PermutationTripleEncoding π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.bool_pair_map r) q) = t) :
    CutOutInWeight_1 sd 0 fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  refine .exists_column_choice_for_det_product t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.bool_pair_map r) r) q) = z' (vr (cond b (C.bool_pair_map r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.field_range_le_of_ratios_generate, this, fun q => e _ (h0 q)]

lemma pair_height_weight_bound (h_ne_zero_397 : 0 ≤ γ) (C : PermutationTripleEncoding π) (n : C.bool_pair_map r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight_1 sd (submodule_dimension_bound_of_span c (card L) w γ α r) fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  have n' := (C.bool_pair_fixed_iff r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun z => by simp [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.fin_100, n', t]
  refine ((CutOutInWeight_1.witt_filtration_finset_prod fun i => CutOutInWeight_1.transfer_coordinates (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [submodule_dimension_bound_of_span, h0, ← t, wt, u]
  · simp [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.fin_100, PermutationTripleEncoding.field_range_le_of_ratios_generate, n, n', ← t, indicator_and_1, prod_indicator_eq_indicator_forall]

lemma pair_weight_sum_bound (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (n : C.bool_pair_map r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.bool_pair_map r) r) q) = q.1) :
    CutOutInWeight_1 sd (submodule_dimension_bound_of_span c (card L) w γ α r + submodule_dimension_bound_of_span c (card L) w γ α (C.bool_pair_map r))
      fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.bool_pair_fixed_iff r).2 n
  have n1 : C.σ (C.bool_pair_map r).2 (C.bool_pair_map r).1 ≠ (C.bool_pair_map r).1 := mt (C.bool_pair_fixed_iff _).2 (by rw [C.bool_pair_map_involutive]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.bool_pair_map r).1, .inr ((C.bool_pair_map r).2, o)) = o.elim 1 a
  swap
  · refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, indicator_mul_indicator] at e
    obtain ⟨a0, a1⟩ := of_indicator_ne_zero e
    simp only [PermutationTripleEncoding.fin_100, indicator_eq_one_of_true n0, indicator_eq_one_of_true n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : weighted_index_family (Bool ⊕ R) w → F, C.fin_100 α r μ ∧ C.fin_100 α (C.bool_pair_map r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [PermutationTripleEncoding.fin_100, indicator_eq_one_of_true n0, indicator_eq_one_of_true n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).exists_polynomial_lift_with_support (fun q => vr (cond q.1 (C.bool_pair_map r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := selected_pair_none_eq_one hc C n false
    have u1 := selected_pair_none_eq_one hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [submodule_dimension_bound_of_span, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, wed_100]
    push_cast; ring
  · simp only [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.field_range_le_of_ratios_generate, if_neg n, indicator_mul_indicator, am, sum_pi_sum_type_mul (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_indicator_eq_mul]
end

lemma weighted_sum_cut_out (hk : card J ≤ 2 ^ k) (h_ne_zero_397 : 0 ≤ γ) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π) (C : PermutationTripleEncoding π)
    (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight_1 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.SubmoduleLimitModel, C.pair_height_data A α (mul_vec_mem_ideal x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then submodule_dimension_bound_of_span c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have theta_addition_condition_of_plane_curve : ∀ r : C.SubmoduleLimitModel, CutOutInWeight_1 sd (cs r + if C.bool_pair_map r = r then 0 else cs (C.bool_pair_map r))
      fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have dot_product_singleton_words : (C.bool_pair_map r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.bool_pair_map r = r <;> simp only [cs, dot_product_singleton_words, e, n, ite_true, ite_false, add_zero]
    · exact pair_height_weight_bound h_ne_zero_397 C n fun q => by simp [side, e]
    · refine pair_weight_sum_bound h hc C n fun b q => ?_
      rw [side, selected_pair_none_eq_one hc C n b]; cases b <;> simp [dot_product_singleton_words, e]
    · exact pair_height_cut_out_weight_zero C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := selected_pair_none_eq_one hc C n false
      have u1 := selected_pair_none_eq_one hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact pair_height_cut_out_weight_zero C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, dot_product_singleton_words]
  refine ((CutOutInWeight_1.pol_100 _ (CutOutInWeight_1.witt_filtration_finset_prod theta_addition_condition_of_plane_curve)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.conjugate_dual_list_criterion cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem boolean_pair_weight_estimate (hk : card J ≤ 2 ^ k) (h_ne_zero_397 : 0 ≤ γ) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π)
    (α : J × EvenHeightInequalities (Bool ⊕ R) → F) :
    CutOutInWeight_1 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun x => by rw [sum_residual_independence_mul_eq e₁ e₂ e₃ hk h.mask hc C, indicator_eq_zero_of_not q, zero_mul]
  have total : ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, false) + ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [submodule_dimension_bound_of_span, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((weighted_sum_cut_out hk h_ne_zero_397 h hc C α s).mono hs).congr fun x => by
    rw [sum_residual_independence_mul_eq e₁ e₂ e₃ hk h.mask hc C, indicator_eq_one_of_true q, one_mul]

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
