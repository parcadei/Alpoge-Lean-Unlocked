module

public import P.AlgebraicIndependentOfAdjoinEqTop_M44885

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def FiltrationPairAgreement (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem flat_bound_insert (F : Flat) (y : P → double_block_equiv) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → FiltrationPairAgreement S c x) (q : P) :
    F.val (is_term_eval_section (fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (insert q S) c x) * T x) y) ≤
      F.val (is_term_eval_section T y) + (witt_lift_binary_variable_weight (y '' (insert q S : Finset P)) - witt_lift_binary_variable_weight (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← family_value_eq_image_lift F, ← family_value_eq_image_lift F]
  refine le_trans (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.tensor_value_of_common_color T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : FiltrationPairAgreement (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v wed_100 => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v wed_100]
  simp only [indicator_congr h, indicator_eq_ite, ite_mul, one_mul, zero_mul]

theorem flat_bound_union (F : Flat) (y : P → double_block_equiv) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → FiltrationPairAgreement S c x) (R : Finset P) :
    F.val (is_term_eval_section (fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (R ∪ S) c x) * T x) y) ≤
      F.val (is_term_eval_section T y) + (witt_lift_binary_variable_weight (y '' (R ∪ S : Finset P)) - witt_lift_binary_variable_weight (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, indicator_eq_one_of_true (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := flat_bound_insert F y (fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => residual_independence_nonzero_consequence (left_ne_zero_of_mul hx)) q
    have e : (fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (insert q R ∪ S) c x) * T x) =
        fun x => algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (insert q (R ∪ S)) c x) * (algebraic_independent_of_adjoin_eq_top (FiltrationPairAgreement (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← indicator_and_1, insert_union]
      congr 1
      exact indicator_congr ⟨fun h => ⟨h, fun u hu v wed_100 => h u (mem_insert_of_mem hu) v (mem_insert_of_mem wed_100)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem flat_bound_change_support (F : Flat) (y : P → double_block_equiv) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (analytic_condition_12 : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, FiltrationPairAgreement (S b) (c b) x)
    (β : Finset B) :
    F.val (is_term_eval_section (fun x => algebraic_independent_of_adjoin_eq_top (∀ b ∈ β, FiltrationPairAgreement (S' b) (c b) x) * T x) y) ≤
      F.val (is_term_eval_section T y) + (∑ b ∈ β, (witt_lift_binary_variable_weight (y '' S' b) - witt_lift_binary_variable_weight (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := flat_bound_union F y (fun x => algebraic_independent_of_adjoin_eq_top (∀ b ∈ β, FiltrationPairAgreement (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (analytic_condition_12 b)] at h
    simp only [forall_mem_insert, indicator_and_1, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem filtration_agreement_of_lift_ne_zero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : power_series_lift_of_generators w f x ≠ 0) : FiltrationPairAgreement S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v wed_100 => (key u hu).trans (key v wed_100).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem sum_congr_of_nonzero [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (analytic_condition_12 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    power_series_lift_of_generators w (fun p h x => f p h x * algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      algebraic_independent_of_adjoin_eq_top (∀ b, FiltrationPairAgreement (S' b) (c b) x) * power_series_lift_of_generators w f x := by
  simp only [power_series_lift_of_generators, mul_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, FiltrationPairAgreement (S' b) (c b) x := by
    refine ⟨fun k b u hu v wed_100 => (k u b hu).trans (k v b wed_100).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (analytic_condition_12 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [indicator_congr key]
  ring

theorem weighted_flat_label_bound [Fintype H] [Fintype B] (F : Flat) (y : P → double_block_equiv) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (analytic_condition_12 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (is_term_eval_section (power_series_lift_of_generators w fun p h x => f p h x * algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (is_term_eval_section (power_series_lift_of_generators w f) y) + (∑ b, (witt_lift_binary_variable_weight (y '' S' b) - witt_lift_binary_variable_weight (y '' S b))) * Real.log (Fintype.card M) := by
  have h := flat_bound_change_support F y (power_series_lift_of_generators w f) c hS analytic_condition_12 (fun x hx b => filtration_agreement_of_lift_ne_zero (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (sum_congr_of_nonzero w hS analytic_condition_12 hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem support_label_compatibility [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (analytic_condition_12 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (power_series_lift_of_generators w fun p h x => f p h x * algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : power_series_lift_of_generators w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [sum_congr_of_nonzero w hS analytic_condition_12 hf, h]; simp)

end Ari_102.FiniteConfigurations.FiniteSelections
