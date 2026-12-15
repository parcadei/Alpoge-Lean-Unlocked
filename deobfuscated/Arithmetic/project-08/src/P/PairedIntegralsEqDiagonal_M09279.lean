module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {satisfies_polynomial_system_1 Wo h_arg_2154 h_arg_2459 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_arg_2154 v)] [∀ v, Fintype (h_arg_2459 v)]

def rational_family_order_bound (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : satisfies_polynomial_system_1 v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def order_bound_add (S : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (T : (∀ v, h_arg_2154 v × h_arg_2459 v) → ℚ)
    (x : ∀ v, (satisfies_polynomial_system_1 v × h_arg_2154 v) × (Wo v × h_arg_2459 v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def tensor_power_height_bound (n : ℕ) (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (x : ∀ v, (Fin n → satisfies_polynomial_system_1 v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace FiniteSumIntegrals
set_option linter.unusedSectionVars false

private theorem map_update_eq_update {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem rational_family_order_bound_add {S : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {T : (∀ v, h_arg_2154 v × h_arg_2459 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : rational_family_order_bound S ord h) (hT : rational_family_order_bound T ord h') : rational_family_order_bound (order_bound_add S T) ord (h + h') := by
  obtain ⟨p, p0, extend_configuration_weights, psum, pS⟩ := hS
  obtain ⟨q, q0, h_arg_10132, quot_of_size_sum, augmented_variable⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (extend_configuration_weights v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (h_arg_10132 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [map_update_eq_update (X := fun w => (satisfies_polynomial_system_1 w × h_arg_2154 w) × (Wo w × h_arg_2459 w)) fun w a => (a.1.1, a.2.1),
      map_update_eq_update (X := fun w => (satisfies_polynomial_system_1 w × h_arg_2154 w) × (Wo w × h_arg_2459 w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (quot_of_size_sum v _)
  · rw [order_bound_add, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (augmented_variable _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem tensor_power_order_bound {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h) (n : ℕ) :
    rational_family_order_bound (tensor_power_height_bound n T) ord (n * h) := by
  obtain ⟨p, p0, extend_configuration_weights, psum, matrix_tuple_value⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => extend_configuration_weights v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := map_update_eq_update (X := fun w => (Fin n → satisfies_polynomial_system_1 w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [tensor_power_height_bound, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => matrix_tuple_value _

section exists_complementary_rank_minor
variable (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def paired_integrals_eq_diagonal (k : ℕ) (x : ∀ v, satisfies_polynomial_system_1 v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem paired_integrals_nonneg (k : ℕ) (x : ∀ v, satisfies_polynomial_system_1 v × Wo v) : 0 ≤ paired_integrals_eq_diagonal T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem paired_integrals_congr {k k' : ℕ} {x y : ∀ v, satisfies_polynomial_system_1 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : paired_integrals_eq_diagonal T ord k x = paired_integrals_eq_diagonal T ord k' y := by
  classical
  unfold paired_integrals_eq_diagonal
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem paired_integral_succ_le (k : ℕ) (x : ∀ v, satisfies_polynomial_system_1 v × Wo v) : paired_integrals_eq_diagonal T ord (k + 1) x ≤ paired_integrals_eq_diagonal T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem growth_bound_of_large_scale (v : V) (x : ∀ v, satisfies_polynomial_system_1 v × Wo v) :
    ∑ a : satisfies_polynomial_system_1 v, paired_integrals_eq_diagonal T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ paired_integrals_eq_diagonal T ord (ord v) x := by
  classical
  rw [paired_integrals_eq_diagonal, ← sum_fiberwise _ fun x' : ∀ v, satisfies_polynomial_system_1 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem abs_le_paired_integrals (k : ℕ) (x : ∀ v, satisfies_polynomial_system_1 v × Wo v) : |(T x : ℝ)| ≤ paired_integrals_eq_diagonal T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem fiber_sum_exponential_bound (h_loc_11950 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (satisfies_polynomial_system_1 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : rational_family_order_bound T ord h := by
  let p : V → (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else paired_integrals_eq_diagonal T ord (ord v + 1) x / paired_integrals_eq_diagonal T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (paired_integrals_nonneg ..) (paired_integrals_nonneg ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases wed_100 : v = t
    · simp only [p, wed_100, ite_true]
    have := hW v wed_100
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := h_loc_11950 e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, paired_integrals_congr T ord (fun _ => Iff.rfl) h2, paired_integrals_congr T ord (fun _ => Iff.rfl) h3]
  · by_cases wed_100 : v = t
    · subst wed_100
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : satisfies_polynomial_system_1 v) : paired_integrals_eq_diagonal T ord (ord v) (Function.update x v (a, (x v).2)) = paired_integrals_eq_diagonal T ord (ord v) x :=
      paired_integrals_congr T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, wed_100, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (growth_bound_of_large_scale T ord v x) (paired_integrals_nonneg ..)
  have valuation_sub_le_of_successive_bounds : ∀ k, ord t + 1 ≤ k → paired_integrals_eq_diagonal T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun wed_100 => by_contra fun eva_108 => (ht v eva_108).not_ge (Nat.le_of_lt_succ wed_100), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v wed_100 => ite_eq_left ((only v).1 (mem_filter.1 wed_100).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases wed_100 : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := wed_100
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, h_loc_11950.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (paired_integrals_nonneg T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ paired_integral_succ_le T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have sta_101 (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 wed_100 u
          omega
        simp only [sta_101]
        exact (paired_integral_succ_le T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (abs_le_paired_integrals T ord _ x).trans (valuation_sub_le_of_successive_bounds (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end exists_complementary_rank_minor
end FiniteSumIntegrals
end Ari_102.FiniteConfigurations
