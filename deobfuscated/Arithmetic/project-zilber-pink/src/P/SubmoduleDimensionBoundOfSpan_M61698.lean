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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : MonomialParameters} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData}
  {c : J → Option (Bool × Fin τ) → F}

def PermutationTripleEncoding.fin_100 (C : PermutationTripleEncoding π) (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (r : J × Bool) (μ : weighted_index_family (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    algebraic_independent_of_adjoin_eq_top (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def PermutationTripleEncoding.pair_height_data (C : PermutationTripleEncoding π) (A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData)
    (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : DifferentialHeightData :=
  ∑ μ, (algebraic_independent_of_adjoin_eq_top (C.fin_100 α r μ) * if C.bool_pair_map r = r then 1 else algebraic_independent_of_adjoin_eq_top (C.fin_100 α (C.bool_pair_map r) μ)) *
    C.field_range_le_of_ratios_generate A X r μ
def submodule_dimension_bound_of_span (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × EvenHeightInequalities (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_residual_independence_mul_eq (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π)
    (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (x) :
    ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) =
      algebraic_independent_of_adjoin_eq_top (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.SubmoduleLimitModel, C.pair_height_data A α (mul_vec_mem_ideal x v) r := by
  refine (sum_field_realizations e₁ e₂ e₃ hk h2 h C x fun y => algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.SubmoduleLimitModel → weighted_index_family (Bool ⊕ R) w → F,
      (algebraic_independent_of_adjoin_eq_top (∀ j, C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : DifferentialHeightData) =
        algebraic_independent_of_adjoin_eq_top (∀ j b, c j none = α (j, .inl b)) * algebraic_independent_of_adjoin_eq_top (∀ p, C.fin_100 α p (μ (C.rep p))) := fun μ => by
    rw [indicator_mul_indicator]
    exact indicator_congr (by
      simp only [PermutationTripleEncoding.fin_100, PermutationTripleEncoding.height_estimate_of_quartic_duplication, Prod.forall, Sum.forall, relation_generator_left_value, residual_weight_eq e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.SubmoduleLimitModel → weighted_index_family (Bool ⊕ R) w → F, (algebraic_independent_of_adjoin_eq_top (∀ p, C.fin_100 α p (μ (C.rep p))) : DifferentialHeightData) =
      ∏ r : C.SubmoduleLimitModel, (algebraic_independent_of_adjoin_eq_top (C.fin_100 α r (μ r)) *
        if C.bool_pair_map r = r then 1 else algebraic_independent_of_adjoin_eq_top (C.fin_100 α (C.bool_pair_map r) (μ r))) :=
    fun μ => by
      rw [← prod_indicator_eq_indicator_forall, prod_pair C.conjugate_dual_list_criterion]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.rep_bool_pair_map, C.rep_val]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, PermutationTripleEncoding.pair_height_data]
  refine congrArg (algebraic_independent_of_adjoin_eq_top (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sum_pi_prod_eq_prod_sum fun (r : C.SubmoduleLimitModel) μ => algebraic_independent_of_adjoin_eq_top (C.fin_100 α r μ) *
    ((if C.bool_pair_map r = r then 1 else algebraic_independent_of_adjoin_eq_top (C.fin_100 α (C.bool_pair_map r) μ)) * C.field_range_le_of_ratios_generate A (mul_vec_mem_ideal x v) r μ)

lemma selected_pair_none_eq_one (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {r : J × Bool} (n : C.bool_pair_map r ≠ r) (b : Bool) :
    c (cond b (C.bool_pair_map r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.bool_pair_fixed_iff r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, PermutationTripleEncoding.bool_pair_map, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × EvenHeightInequalities (Bool ⊕ R) → F}
  {r : J × Bool}

lemma pair_height_cut_out_weight_zero (C : PermutationTripleEncoding π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.bool_pair_map r) q) = t) :
    CutOutInWeight_1 sd 0 fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  refine CutOutInWeight_1.exists_column_choice_for_det_product t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.bool_pair_map r) q) = z' (vr (C.bool_pair_map r) q) := fun q => H _ (h1 q)
  simp only [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.field_range_le_of_ratios_generate, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma pair_height_weight_bound (h_ne_zero_397 : 0 ≤ γ) (C : PermutationTripleEncoding π) (n : C.bool_pair_map r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight_1 sd (submodule_dimension_bound_of_span c (card L) w γ α r) fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.bool_pair_fixed_iff r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have wed_100 : ∀ z : Λ → F, C.pair_height_data A α (fun p q => z (vr p q)) r =
        algebraic_independent_of_adjoin_eq_top (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.field_range_le_of_ratios_generate, PermutationTripleEncoding.fin_100, n, hs, ha, ← indicator_mul_indicator]
    have wei_121 : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have tez_100 : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((CutOutInWeight_1.witt_filtration_finset_prod fun i => CutOutInWeight_1.transfer_coordinates (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [wed_100, ← prod_indicator_eq_indicator_forall]
    by_cases hc : c r.1 none = 1 <;> simp [submodule_dimension_bound_of_span, wei_121, tez_100, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [indicator_eq_zero_of_not (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma pair_weight_sum_bound (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (n : C.bool_pair_map r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.bool_pair_map r) r) q) = q.1) :
    CutOutInWeight_1 sd (submodule_dimension_bound_of_span c (card L) w γ α r + submodule_dimension_bound_of_span c (card L) w γ α (C.bool_pair_map r))
      fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.bool_pair_fixed_iff r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, bracket_quadratic_form_le⟩ := hQ
    have h_measurable_7 : ∀ μ : weighted_index_family (Bool ⊕ R) w → F,
        (C.fin_100 α r μ ∧ C.fin_100 α (C.bool_pair_map r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [PermutationTripleEncoding.fin_100, PermutationTripleEncoding.bool_pair_map, n', n'', ne_eq, not_false_eq_true, indicator_true, one_mul, q0, bracket_quadratic_form_le,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have com_102 : ∀ X : J × Bool → Bool × L → F, C.pair_height_data A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.bool_pair_map r) r))) := fun X => by
      simp only [PermutationTripleEncoding.pair_height_data, PermutationTripleEncoding.field_range_le_of_ratios_generate, n, ↓reduceIte, indicator_mul_indicator, h_measurable_7]
      rw [sum_pi_sum_type_mul]
      simp only [Sum.elim_inl, ← mul_sum]
      exact sum_indicator_eq_mul _ _
    have c0 : c r.1 none = 1 := selected_pair_none_eq_one hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := selected_pair_none_eq_one hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).exists_polynomial_lift_with_support (h_loc_505 := sd) (fun q => vr (cond q.1 (C.bool_pair_map r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => com_102 fun p q => z (vr p q)
    simp [submodule_dimension_bound_of_span, PermutationTripleEncoding.bool_pair_map, c0, c1, q0, bracket_quadratic_form_le, wo, wed_100]
    ring
  · refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun z => ?_
    simp only [PermutationTripleEncoding.pair_height_data, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [indicator_mul_indicator, indicator_eq_zero_of_not, zero_mul]
    rintro ⟨h1, h2⟩
    have symmetric_shear_conjugation : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', PermutationTripleEncoding.bool_pair_map] using (h2 o).symm
    have complex_linear_part_basis : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => symmetric_shear_conjugation (some j)
    exact hQ ⟨fun o => (symmetric_shear_conjugation o).trans (by rw [complex_linear_part_basis]), fun o => (g1 o).trans (by rw [complex_linear_part_basis])⟩
end

lemma weighted_sum_cut_out (hk : card J ≤ 2 ^ k) (h_ne_zero_397 : 0 ≤ γ) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π)
    (C : PermutationTripleEncoding π) (α : J × EvenHeightInequalities (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight_1 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.SubmoduleLimitModel, C.pair_height_data A α (mul_vec_mem_ideal x v) r := by
  obtain ⟨vr, h_loc_306⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have module_condition_of_valuation_and_aut : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [h_loc_306]
    cases b <;> cases t <;> cases s <;> simp
  have h_loc_3846 : ∀ x v, mul_vec_mem_ideal x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [mul_vec_mem_ideal, h_loc_306]; split_ifs <;> rfl
  have hb : ∀ r : C.SubmoduleLimitModel, CutOutInWeight_1 (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then submodule_dimension_bound_of_span c (card L) w γ α r +
        (if C.bool_pair_map r = r then 0 else submodule_dimension_bound_of_span c (card L) w γ α (C.bool_pair_map r)) else 0)
      fun z => C.pair_height_data A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.bool_pair_map r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact pair_height_weight_bound h_ne_zero_397 C n fun q => by rw [module_condition_of_valuation_and_aut, if_pos ht]
      · rw [if_neg ht]
        exact pair_height_cut_out_weight_zero C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [module_condition_of_valuation_and_aut, if_neg ht]) fun q => by rw [n, module_condition_of_valuation_and_aut, if_neg ht]
    · have a0 : c r.1.1 none = 1 := selected_pair_none_eq_one hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := selected_pair_none_eq_one hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine pair_weight_sum_bound h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [module_condition_of_valuation_and_aut, PermutationTripleEncoding.bool_pair_map, a0, a1]
      · rw [if_neg ht]
        exact pair_height_cut_out_weight_zero C (t := r.1.2) (fun q => by simp [module_condition_of_valuation_and_aut, ht, a0])
          fun q => by simp [module_condition_of_valuation_and_aut, PermutationTripleEncoding.bool_pair_map, ht, a1]
  refine ((CutOutInWeight_1.pol_100 (fun q : J × L => decide (c q.1 none = 1) && !s) (CutOutInWeight_1.witt_filtration_finset_prod hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [h_loc_3846]
  have hsum : ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then submodule_dimension_bound_of_span c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.conjugate_dual_list_criterion]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.bool_pair_map r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.bool_pair_map r = r <;> simp [ht, n, hm]

theorem boolean_pair_weight_estimate (hk : card J ≤ 2 ^ k) (h_ne_zero_397 : 0 ≤ γ) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π)
    (α : J × EvenHeightInequalities (Bool ⊕ R) → F) :
    CutOutInWeight_1 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  refine CutOutInWeight_1.congr ?_ fun x => sum_residual_independence_mul_eq e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [indicator_eq_one_of_true hl, one_mul]
    have lie_102 : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have twm_100 : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [lie_102, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have analytic_tensor_entry : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [lie_102, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, false) + ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [lie_102 (c · none), twm_100, analytic_tensor_entry, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [submodule_dimension_bound_of_span]; ring
    have := mul_nonneg h_ne_zero_397 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, false) ≤ ∑ j, submodule_dimension_bound_of_span c (card L) w γ α (j, true)
    · exact (weighted_sum_cut_out hk h_ne_zero_397 h hc C α false).mono (by linarith)
    · exact (weighted_sum_cut_out hk h_ne_zero_397 h hc C α true).mono (by linarith)
  · simp only [indicator_eq_zero_of_not hl, zero_mul]
    exact CutOutInWeight_1.exists_bounded_local_ideal_expansion
end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
