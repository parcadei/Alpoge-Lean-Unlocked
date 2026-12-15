module

public import P.FiberCardProdLeCardFin_M14297

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (MarkedLabel → Q) → ℚ) (R : Fin J → (MarkedLabel → Q) → ℚ)

def weighted_sum_on_count_fibre (c : Fin 3) (o : Option (Fin J)) : (MarkedLabel → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def uniform_bound_of_galois_measure (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : MarkedLabel → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, weighted_sum_on_count_fibre L R (ω i) (ν i) fun l => z l i else 0

def marked_label_weight_2 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : MarkedLabel → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem combination_eq_sum_measures (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) : prime_bound_finset_combination L k τ = ∑ ν, uniform_bound_of_galois_measure L R τ ν := by
  have hp : ∀ c z, L c z = ∑ o, weighted_sum_on_count_fibre L R c o z := fun c z => by
    by_cases hc : c = 0 <;> simp [weighted_sum_on_count_fibre, hc, h]
  funext z
  simp only [prime_bound_finset_combination, uniform_bound_of_galois_measure, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp only [hp, prod_univ_sum, Fintype.piFinset_univ]
  · simp

theorem measure_term_smul (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    uniform_bound_of_galois_measure (q • L) (q • R) τ ν = q ^ k • uniform_bound_of_galois_measure L R τ ν := by
  have hp : ∀ c o z, weighted_sum_on_count_fibre (q • L) (q • R) c o z = q * weighted_sum_on_count_fibre L R c o z := fun c o z => by
    by_cases hc : c = 0 <;> cases o <;> simp [weighted_sum_on_count_fibre, hc]
  funext z
  simp [uniform_bound_of_galois_measure, hp, prod_mul_distrib, mul_sum]

theorem sum_abs_measure_le_pow (τ : Fin 3 → ℕ) : ∑ ν : Fin k → Option (Fin J), ∑ z, |(uniform_bound_of_galois_measure L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(weighted_sum_on_count_fibre L R c o z : ℝ)|) ^ k := by
  rw [Fintype.sum_pow]
  refine sum_le_sum fun ν _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [uniform_bound_of_galois_measure, Rat.cast_sum]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piComm _).sum_comp]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · simp [abs_prod, Equiv.piComm, Function.swap]
  · simpa using prod_nonneg fun _ _ => abs_nonneg _

theorem galois_weight_product_factorization (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : MarkedLabel → Fin k → Q) :
    uniform_bound_of_galois_measure L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * marked_label_weight_2 L τ ν fun l i => z l i := by
  rw [uniform_bound_of_galois_measure, marked_label_weight_2, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc : ∀ c, #{i | ω i = c} = τ c
  swap
  · simp [hc]
  rw [ite_eq_left hc, ite_and, ite_eq_left hc]
  split_ifs with hω
  · rw [← prod_subtype (p := fun i => ν i = none) {i | ν i = none} (by simp) fun i => L (ω i) fun l => z l i,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hω i
    cases hi : ν i <;> simp_all [weighted_sum_on_count_fibre]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    rw [mul_zero]
    refine prod_eq_zero (mem_univ i) ?_
    cases hi' : ν i <;> simp_all [weighted_sum_on_count_fibre]

theorem integral_coefficient_product (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (marked_label_weight_2 L τ ν) := by
  choose n hn using h
  exact fun z => ⟨∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, n (ω i) fun l => z l i else 0, by simp [marked_label_weight_2, hn]⟩

theorem coefficient_zero_of_support_mismatch {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    uniform_bound_of_galois_measure L R τ ν = 0 := by
  funext z
  rw [galois_weight_product_factorization, marked_label_weight_2, sum_eq_zero, mul_zero, Pi.zero_apply]
  refine fun ω _ => ite_eq_right fun hω => h ?_
  simp only [← hω.1 0, hω.2]

variable {u : ℕ} {p : Fin J → ℕ}

theorem coefficient_weight_constraint (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, permutation_statistic_condition marked_label (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    permutation_statistic_condition marked_label (uniform_bound_of_galois_measure L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (hQ ▸ Nat.two_pow_pos u)
  have h1 : ∀ o : Option (Fin J), permutation_statistic_condition marked_label (o.elim 1 R) fun e =>
      2 ^ ![o.elim 0 p, o.elim 0 p, o.elim 0 fun j => u - p j, o.elim 0 fun j => u - p j] e := by
    rintro (_ | j)
    exacts [permutation_statistic_condition.tendsto_of_flat_valuation_transfer.mono fun _ => Nat.one_le_two_pow, hR j]
  have h2 := (permutation_statistic_condition.family_comparison_of_pointwise (X := fun _ _ => Q) fun i => h1 (ν i)).exists_bounded_integer_kernel_generators (permutation_statistic_card_pow (integral_coefficient_product hL τ ν))
  refine permutation_statistic_condition.mono ((tensor_comparison.sub' (fun _ x => (x, fun i => x i)) (galois_weight_product_factorization τ ν)).trans h2) fun e => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul, prod_pow_eq_pow_sum, pow_add, mul_assoc,
    ← ha, ← hb]
  fin_cases e <;> rfl

theorem permutation_statistic_sum (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, permutation_statistic_condition marked_label (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ) (P : ℕ) :
    permutation_statistic_condition marked_label (∑ ν : Fin k → Option (Fin J), if ∑ i, (ν i).elim 0 p = P then uniform_bound_of_galois_measure L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  have h1 : ∀ ν : Fin k → Option (Fin J), permutation_statistic_condition marked_label (if ∑ i, (ν i).elim 0 p = P then uniform_bound_of_galois_measure L R τ ν else 0)
      fun e => 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := fun ν => by
    split_ifs with hP
    swap
    · exact permutation_statistic_condition.exists_bounded_local_ideal_expansion
    by_cases hm : #{i | ν i ≠ none} = τ 0
    swap
    · exact coefficient_zero_of_support_mismatch (L := L) (R := R) hm ▸ permutation_statistic_condition.exists_bounded_local_ideal_expansion
    have hsum : P + ∑ i, (ν i).elim 0 (fun j => u - p j) = u * τ 0 := by
      rw [← hP, ← hm, ← sum_add_distrib, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases ν i <;> simp [hp]
    have hcard := card_filter_add_card_filter_not (s := univ) fun i => ν i = none
    rw [card_univ, Fintype.card_fin] at hcard
    exact coefficient_weight_constraint hQ hL hR τ ν (by omega) (by omega) (by simp only [ne_eq] at hm; omega)
  have h2 := (tensor_comparison.pol_100 h1).trans (tensor_comparison.exists_bounded_integer_kernel_generators permutation_statistic_product (tensor_comparison.exists_root_reflection_matrix _))
  exact permutation_statistic_condition.mono (h2.trans (permutation_statistic_condition.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _) (tensor_comparison.exists_root_reflection_matrix _))) fun e => by simp

theorem sum_log_block_bounds_le {m : ℕ} (blo_104 : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have exh_100 : ∀ a b : ℕ, Real.log (((J + 1) ^ k) ^ a * 2 ^ b : ℕ) = a * (k * Real.log (J + 1)) + b * Real.log 2 :=
    fun a b => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hJ' : (1 : ℝ) ≤ J := Nat.one_le_cast.2 blo_104
  have h1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : ((min P (u * m) : ℕ) : ℝ) + (u * m - P : ℕ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [exh_100]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h4 := congrArg (· * Real.log 2) h2
  push_cast at h4 ⊢
  linarith

end finite_index_family_2

end Ari_102
