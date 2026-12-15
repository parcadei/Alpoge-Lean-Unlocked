module

public import P.ArithmeticCompatibilityOfThreeComparis_M14917
public import P.FinsuppWeightBound_M23293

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
  IndicatorDecomposition D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev exists_unimodular_of_eval_independent (b : Bool) : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w := .inl (.inl (.inl (.inl b)))
def constraint_indicator_product (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : J → BranchedFiberData x w → F) (t : J → Bool × BranchedFiberData x w → F) (v : J → period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c) * (algebraic_independent_of_adjoin_eq_top (∀ j, v j = v (bool_pair_map c j)) *
    ∏ j, exists_scaled_comparison_maps A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma assignment_indicator_factorization {R : Type} {a : Bool ⊕ R → F} (h : wed_100 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : finite_support_data, algebraic_independent_of_adjoin_eq_top ((fun c => if st = some c then 1 else 0) = k) * algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) =
      (algebraic_independent_of_adjoin_eq_top ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : DifferentialHeightData) := by
  obtain ⟨s, hs⟩ : ∃ s : finite_support_data, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [wed_100, weight_equals_sum_over_fibers, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, assignment_compatible a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← indicator_congr (hs c), indicator_eq_one_eq_self]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, indicator_eq_one_iff_2]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (algebraic_independent_of_adjoin_eq_top (_ = s)), sum_indicator_eq_mul]

lemma period_block_correspondence (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : monomial_support_condition A D i p) (y y' : BranchedFiberData x w → F) (t t' : Bool × BranchedFiberData x w → F) :
    finite_family_count_condition D i p 1 0 (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (y = y') * LevelCorrespondenceLifting t * LevelCorrespondenceLifting t')
      (fun _ (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * LevelCorrespondenceLifting t'))
      fun _ v c => if v (exists_unimodular_of_eval_independent c) = 1 then 1 else 0 := by
  refine (family_count_mul (m' := 0) (finite_family_count_condition.tendsto_of_flat_valuation_transfer fun _ : Unit => h2 (cond · y' y) t) (fun _ => LevelCorrespondenceLifting t') (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
    fun _ => by simpa [LevelCorrespondenceLifting] using integral_bound_le_one _).congr (fun _ => by simp only [LevelCorrespondenceLifting, ← indicator_mul_indicator, cond]; ring) fun _ k => ?_
  simp only [sum_fun_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset finite_support_data))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (assignment_indicator_factorization (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma branched_fiber_count_identity (t : Bool × BranchedFiberData x w → F) : finite_family_count_condition D i p 1 0 (fun _ : Unit => LevelCorrespondenceLifting t)
    (fun _ (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) => algebraic_independent_of_adjoin_eq_top ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * LevelCorrespondenceLifting t)
    fun _ v c => if v (exists_unimodular_of_eval_independent c) = 1 then 1 else 0 := by
  refine ((finite_family_count_condition.const (f := fun _ : Unit => LevelCorrespondenceLifting t) (m := 0) (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928)
    fun _ => by simpa [LevelCorrespondenceLifting] using integral_bound_le_one _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (algebraic_independent_of_adjoin_eq_top (_ = (0 : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F))), sum_indicator_eq_mul]
  simp

lemma exists_independent_lifting_coefficients (h0 : relation_supported_on A) (h1 : coefficient_order_condition A) (h2 : monomial_support_condition A D i p) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : J → BranchedFiberData x w → F)
    (t : J → Bool × BranchedFiberData x w → F) :
    finite_family_count_condition D i p (card J) 0 (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ i j, compatible_rows c i j → ∀ k, y i k = y j k) * ∏ j, LevelCorrespondenceLifting (t j))
      (fun _ => constraint_indicator_product A c y t) fun _ v b => wt fun j => v j (exists_unimodular_of_eval_independent b) * c j (.inl false) := by
  by_cases wed_100 : lifting_coefficient_condition c
  swap
  · exact count_condition_of_zero (fun _ => by simp [wed_100]) fun _ _ => by simp [constraint_indicator_product, wed_100]
  have h := positive_trace_bool_pair c wed_100
  let f := fun j (v : period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F) => exists_scaled_comparison_maps A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => algebraic_independent_of_adjoin_eq_top (c j (.inl true) = 1 → ∀ k, y j k = y (bool_pair_map c j) k) * LevelCorrespondenceLifting (t j)
  have one : ∀ j : {j // SubmoduleLimitModel c j}, finite_family_count_condition D i p 1 0 (fun _ : Unit => g j * if bool_pair_map c j = j then 1 else g (bool_pair_map c j))
      (fun _ v => f j v * if bool_pair_map c j = j then 1 else f (bool_pair_map c j) v)
      fun _ v b => if v (exists_unimodular_of_eval_independent b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : bool_pair_map c j = j
    · simpa only [f, g, exists_scaled_comparison_maps, n, fixed_coefficient_ne_one h n, ite_true, ite_false, mul_one, false_imp_iff, indicator_true, one_mul]
        using branched_fiber_count_identity (t j)
    · have k := limit_model_coordinates h n a
      refine (period_block_correspondence h0 h1 h2 (y j) (y (bool_pair_map c j)) (t j) (t (bool_pair_map c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (bool_pair_map c j) <;> simp [e]
      · simp only [f, exists_scaled_comparison_maps, n, k, ite_true, ite_false]
  refine finite_condition_congr_1 (n := fun _ v b => ∑ j : {j // SubmoduleLimitModel c j}, if v j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0)
    (((finite_family_count_condition.witt_filtration_finset_prod one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [indicator_congr (and_iff_right wed_100), compatible_rows_iff_permutation_invariant h, ← prod_indicator_eq_indicator_forall, ← prod_mul_distrib, prod_pair (permutation_label_dichotomy h)]
  · simp only [constraint_indicator_product, wed_100, indicator_true, one_mul]
    exact sum_invariant_assignments (permutation_label_dichotomy h) (fun v : {j // SubmoduleLimitModel c j} → period_block_projection x w ⊕ HomogeneousMonomialCircuit x w → F =>
      algebraic_independent_of_adjoin_eq_top ((fun b => ∑ j, if v j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (ultrametric_theta_torsion_criterion h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (SubmoduleLimitModel c)) (by simp) fun j => if v j (exists_unimodular_of_eval_independent b) = 1 then 1 else 0, sum_filter,
      weight_equals_sum_over_fibers]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (exists_unimodular_of_eval_independent b) = 1
    · have := not_not.1 fun o => cast_mul_eq_one.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, SubmoduleLimitModel, this]
    · simp [cast_mul_eq_one.1 a]

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
