module

public import P.ArithmeticCompatibilityOfThreeComparis_M14917
public import P.FinsuppWeightBound_M23293
import P.MaskedCoefficientBounds_M15760

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : MonomialParameters} {J PrimeAdicLiftingHypotheses : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] (A : finite_window x w)

def monomial_support_condition (D i : ℕ) (p : MonomialParameters) : Prop := ∀ (y : Bool → BranchedFiberData x w → F) t,
  IndicatorDecomposition D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev exists_unimodular_of_eval_independent (b : Bool) : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w := .inl (.inl (.inl (.inl b)))
def constraint_indicator_product (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : J → BranchedFiberData x w → F) (t : J → Bool × BranchedFiberData x w → F)
    (v : J → period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c) * (algebraic_independent_of_adjoin_eq_top (∀ j, v j = v (bool_pair_map c j)) *
    ∏ j, exists_scaled_comparison_maps A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma assignment_indicator_factorization {R : Type} {a : Bool ⊕ R → F} (h : wed_100 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : finite_support_data, algebraic_independent_of_adjoin_eq_top ((fun c => if st = some c then 1 else 0) = k) * algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) =
      (algebraic_independent_of_adjoin_eq_top ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : DifferentialHeightData) := by
  obtain ⟨s, hs⟩ := HeightTransfer_1.exists_unique_compatible_assignment (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, assignment_compatible a st ↔ st = s := hs
  simp only [hs', mul_comm _ (algebraic_independent_of_adjoin_eq_top (_ = s)), sum_indicator_eq_mul, (hs' s).2 rfl _, indicator_eq_one_iff_2]

lemma period_block_correspondence (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : monomial_support_condition A D i p) (y y' : BranchedFiberData x w → F)
    (t t' : Bool × BranchedFiberData x w → F) :
    finite_family_count_condition D i p 1 0 (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (y = y') * LevelCorrespondenceLifting t * LevelCorrespondenceLifting t')
      (fun _ (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          LevelCorrespondenceLifting t'))
      fun _ v c => if v (exists_unimodular_of_eval_independent c) = 1 then 1 else 0 := by
  refine (family_count_mul (m' := 0) (finite_family_count_condition.tendsto_of_flat_valuation_transfer fun _ => h2 (fun b => cond b y' y) t) (fun _ => LevelCorrespondenceLifting t')
    (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ => (integral_bound_le_one _).trans (by simp)).congr
    (fun _ => by simp only [← indicator_mul_indicator, cond_false, cond_true, LevelCorrespondenceLifting]; ring) fun _ k => ?_
  conv_lhs => rw [sum_fun_sum_type, sum_fun_sum_type, sum_fun_sum_type]
  simp only [exists_unimodular_of_eval_independent, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset finite_support_data))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : wed_100 a ≤ 1
  · erw [← assignment_indicator_factorization ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma branched_fiber_count_identity (t : Bool × BranchedFiberData x w → F) : finite_family_count_condition D i p 1 0 (fun _ : Unit => LevelCorrespondenceLifting t)
    (fun _ (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) =>
      algebraic_independent_of_adjoin_eq_top ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * LevelCorrespondenceLifting t)
    fun _ v c => if v (exists_unimodular_of_eval_independent c) = 1 then 1 else 0 := by
  have z (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := period_block_projection x w) (β := HomogeneousMonomialCircuit x w)]
  refine ((finite_family_count_condition.const (f := fun _ : Unit => LevelCorrespondenceLifting t) (m := 0) (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
    fun _ => (integral_bound_le_one _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [indicator_congr (z _), mul_left_comm _ (algebraic_independent_of_adjoin_eq_top (_ = (0 : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F))), sum_indicator_eq_mul]
  simp [exists_unimodular_of_eval_independent]

lemma exists_independent_lifting_coefficients (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : monomial_support_condition A D i p) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F)
    (y : J → BranchedFiberData x w → F) (t : J → Bool × BranchedFiberData x w → F) :
    finite_family_count_condition D i p (card J) 0
      (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ i j, compatible_rows c i j → ∀ k, y i k = y j k) * ∏ j, LevelCorrespondenceLifting (t j))
      (fun _ => constraint_indicator_product A c y t) fun _ v b => wt fun j => v j (exists_unimodular_of_eval_independent b) * c j (.inl false) := by
  by_cases hV : lifting_coefficient_condition c
  swap
  · exact count_condition_of_zero (fun _ => by simp [hV]) fun _ _ => by simp [constraint_indicator_product, hV]
  have hπ := positive_trace_bool_pair c hV
  have pair (j : {j // SubmoduleLimitModel c j}) : finite_family_count_condition D i p 1 0
      (fun _ : Unit => if bool_pair_map c j = j then LevelCorrespondenceLifting (t j) else
        algebraic_independent_of_adjoin_eq_top (y j = y (bool_pair_map c j)) * LevelCorrespondenceLifting (t j) * LevelCorrespondenceLifting (t (bool_pair_map c j)))
      (fun _ (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) =>
        exists_scaled_comparison_maps A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if bool_pair_map c j = j then 1 else exists_scaled_comparison_maps A (c (bool_pair_map c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (bool_pair_map c j)) (t (bool_pair_map c j)))
      fun _ v b => if v (exists_unimodular_of_eval_independent b) = 1 then 1 else 0 := by
    by_cases n : bool_pair_map c j = j
    · exact (branched_fiber_count_identity (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [exists_scaled_comparison_maps, n, fixed_coefficient_ne_one hπ n]
    · obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := limit_model_coordinates hπ n j.2
      exact (period_block_correspondence h0 h1 h2 (y j) (y (bool_pair_map c j)) (t j) (t (bool_pair_map c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [exists_scaled_comparison_maps, n, a1, a2, a3, le_one_sub_inv_mul]
  refine finite_condition_congr_1 (n := fun _ v b => ∑ j : {j // SubmoduleLimitModel c j}, if v j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0)
    (((finite_family_count_condition.witt_filtration_finset_prod pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [indicator_congr (and_iff_right hV), indicator_congr (compatible_rows_iff_permutation_invariant hπ y), ← prod_indicator_eq_indicator_forall, ← prod_mul_distrib,
      prod_pair (permutation_label_dichotomy hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : bool_pair_map c j = j
    · simp [n, fixed_coefficient_ne_one hπ n]
    · obtain ⟨a1, -, a3, -⟩ := limit_model_coordinates hπ n j.2
      have e k : y (bool_pair_map c j) k = y j k ↔ y j k = y (bool_pair_map c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, indicator_mul_indicator, and_self, mul_assoc]
  · simp only [constraint_indicator_product, indicator_eq_one_of_true hV, one_mul]
    exact sum_invariant_assignments (permutation_label_dichotomy hπ) (fun (u : _ → _ → F) =>
        algebraic_independent_of_adjoin_eq_top ((fun b => ∑ j, if u j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0) = k))
      fun j v => exists_scaled_comparison_maps A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold constraint_indicator_product at hF
    rw [weight_equals_sum_over_fibers, ← sum_subtype (univ.filter (SubmoduleLimitModel c)) (by simp)
      fun j => if v j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (ultrametric_theta_torsion_criterion h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases eq_zero_or_one_2 (v j (exists_unimodular_of_eval_independent b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases eq_zero_or_one_2 (c j (.inl false)) with r | r <;> simp [e, r, SubmoduleLimitModel, act]

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
