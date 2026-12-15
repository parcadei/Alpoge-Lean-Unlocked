module

public import P.ArithmeticAction_M54149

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace PermutationTripleEncoding
variable (C : PermutationTripleEncoding π)
def bool_pair_map (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev SubmoduleLimitModel := {p : J × Bool // ¬ C.transformed_chart_value p.2 p.1}
lemma bool_pair_fixed_iff (p : J × Bool) : C.bool_pair_map p = p ↔ C.σ p.2 p.1 = p.1 := by simp [bool_pair_map, Prod.ext_iff]
lemma bool_pair_map_involutive (p : J × Bool) : C.bool_pair_map (C.bool_pair_map p) = p := by simp [bool_pair_map, C.inv]
lemma conjugate_dual_list_criterion (p : J × Bool) : C.bool_pair_map (C.bool_pair_map p) = p ∧ (C.bool_pair_map p = p → ¬ C.transformed_chart_value p.2 p.1) ∧
    (C.bool_pair_map p ≠ p → (¬ C.transformed_chart_value (C.bool_pair_map p).2 (C.bool_pair_map p).1 ↔ ¬ ¬ C.transformed_chart_value p.2 p.1)) :=
  ⟨C.bool_pair_map_involutive p, fun h t => C.action_ne_self t ((C.bool_pair_fixed_iff p).1 h), fun h => not_congr (C.transformed_chart_involution_iff_not (mt (C.bool_pair_fixed_iff p).2 h))⟩
def rep (p : J × Bool) : C.SubmoduleLimitModel :=
  if h : C.transformed_chart_value p.2 p.1 then ⟨C.bool_pair_map p, fun t => (C.transformed_chart_involution_iff_not (C.action_ne_self h)).1 t h⟩ else ⟨p, h⟩
lemma rep_val (r : C.SubmoduleLimitModel) : C.rep r.1 = r := dif_neg r.2
lemma rep_bool_pair_map (p : J × Bool) : C.rep (C.bool_pair_map p) = C.rep p := by
  have := C.conjugate_dual_list_criterion p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_eq_or_bool_pair_map (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.bool_pair_map p := by
  unfold rep; split_ifs <;> simp

lemma sum_invariant_eq_sum_representatives {V : Type} [Fintype V] (G : (J × Bool → V) → DifferentialHeightData) :
    ∑ m : J × Bool → V, algebraic_independent_of_adjoin_eq_top (∀ p, m p = m (C.bool_pair_map p)) * G m = ∑ μ : C.SubmoduleLimitModel → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.SubmoduleLimitModel → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_val] using congrFun e r
  · refine mul_eq_zero_of_left (indicator_eq_zero_of_not fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_eq_or_bool_pair_map p with t | t <;> simp only [t, ← e]
  · rw [indicator_eq_one_of_true fun p => by simp only [C.rep_bool_pair_map], one_mul]
end PermutationTripleEncoding

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (weighted_index_family R w ⊕ Bool × L → F) → DifferentialHeightData) (c : J → Option (Bool × Fin τ) → F)

def operator_family_lipschitz_bound (x : J × Bool × L → F) (y : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F) : DifferentialHeightData :=
  ∏ j, Non_101 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def mul_vec_mem_ideal (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def PermutationTripleEncoding.height_estimate_of_quartic_duplication (C : PermutationTripleEncoding π) (m : J × Bool → weighted_index_family R w → F) : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F :=
  relation_generator_set e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def PermutationTripleEncoding.field_range_le_of_ratios_generate (C : PermutationTripleEncoding π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : weighted_index_family R w → F) : DifferentialHeightData :=
  if C.bool_pair_map r = r then algebraic_independent_of_adjoin_eq_top (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.bool_pair_map r) r)))

def finite_family_condition_6 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inactive_block_exponent_eq_zero (h2 : finite_family_condition_6 A) {g g' m x} (h : exists_uniform_homogeneous_map_bound A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [exists_uniform_homogeneous_map_bound, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (eq_zero_or_one_2 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (of_indicator_ne_zero h).1 (.inr (j, i))]

lemma chart_local_index_condition (hk : card J ≤ 2 ^ k) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (y : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F)
    (m : J → Bool × weighted_index_family R w → F) : (∀ j, weighted_block_relation_1 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = relation_generator_set e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.level_coordinate_eq hk _ _)] using (C.scaled_pair_sum C.a).2 rfl (π⁻¹ j)
  · simp [PermutationTripleEncoding.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem addition_formula_derivatives (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (x y) :
    operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y = ∑ v, ∑ m : J × Bool → weighted_index_family R w → F, algebraic_independent_of_adjoin_eq_top (∀ p, m p = m (C.bool_pair_map p)) *
      (algebraic_independent_of_adjoin_eq_top (y = C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m) *
        ∏ p, exists_uniform_homogeneous_map_bound A (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 p.1)) (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 (C.σ p.2 p.1))) (m p) (mul_vec_mem_ideal x v p)) := by
  simp only [operator_family_lipschitz_bound, Non_101, ← sum_pi_prod_eq_prod_sum, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_curry_eq_sum]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, prime_ideal_extension_step, prod_mul_distrib, prod_indicator_eq_indicator_forall] at n
    have ok := of_indicator_ne_zero n.1.1
    obtain rfl : y = relation_generator_set e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact signed_level_set_dichotomy e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_function_uncurry _).trans (sum_congr rfl fun m _ => ?_)
  simp only [prime_ideal_extension_step, prod_mul_distrib, prod_indicator_eq_indicator_forall, Sum.elim_inl, Sum.elim_inr, chart_local_index_condition e₁ e₂ e₃ hk h C, C.transformed_chart_cond hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change IntegralFieldRealization y * (algebraic_independent_of_adjoin_eq_top (y = C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m) * ∏ j, ∏ s, exists_uniform_homogeneous_map_bound A _ _ (m (j, s)) (mul_vec_mem_ideal x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := of_indicator_ne_zero (left_ne_zero_of_mul z)
  refine (relation_generator_indicator e₁ e₂ e₃ hk h C _ fun s y j i t => inactive_block_exponent_eq_zero h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (indicator_congr ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma chart_product_reindex (C : PermutationTripleEncoding π) (μ : C.SubmoduleLimitModel → weighted_index_family R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, exists_uniform_homogeneous_map_bound A (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 p.1)) (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.SubmoduleLimitModel, C.field_range_le_of_ratios_generate A X r (μ r) := by
  rw [prod_pair C.conjugate_dual_list_criterion]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_bool_pair_map, C.rep_val, PermutationTripleEncoding.field_range_le_of_ratios_generate]
  by_cases n : C.bool_pair_map r = r
  · simp [exists_uniform_homogeneous_map_bound, n, (C.bool_pair_fixed_iff _).1 n, r.2, funext_iff (α := L)]
  · have := (C.transformed_chart_involution_iff_not (mt (C.bool_pair_fixed_iff _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [exists_uniform_homogeneous_map_bound, PermutationTripleEncoding.bool_pair_map, r.2, this, mul_comm]

theorem sum_field_realizations (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (x)
    (G : ((J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F) → DifferentialHeightData) : ∑ y, G y * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) =
      ∑ v, ∑ μ : C.SubmoduleLimitModel → weighted_index_family R w → F, G (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.SubmoduleLimitModel, C.field_range_le_of_ratios_generate A (mul_vec_mem_ideal x v) r (μ r) := by
  simp only [addition_formula_derivatives e₁ e₂ e₃ hk h2 h C, C.sum_invariant_eq_sum_representatives, chart_product_reindex, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_indicator_eq_mul]

lemma exists_invariant_height_representation (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {x y}
    (n : operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0) :
    ∃ m : J × Bool → weighted_index_family R w → F, (∀ p, m p = m (C.bool_pair_map p)) ∧ y = C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m := by
  rw [addition_formula_derivatives e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul n), of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma mul_vec_bool_pair_compatibility (C : PermutationTripleEncoding π) (x : J × Bool × L → F) :
    (algebraic_independent_of_adjoin_eq_top (∀ y i, x (y, false, i) = x (π y, true, i)) : DifferentialHeightData) =
      ∑ v, algebraic_independent_of_adjoin_eq_top (∀ p i, mul_vec_mem_ideal x v p (false, i) = mul_vec_mem_ideal x v (C.bool_pair_map p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, mul_vec_mem_ideal, PermutationTripleEncoding.bool_pair_map, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_indicator_eq_indicator (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
