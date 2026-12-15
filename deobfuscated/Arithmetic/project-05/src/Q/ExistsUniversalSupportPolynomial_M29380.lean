module
public import Q.ExistsUniformValuationBoundOfIsAlgebra_M38425
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace FiniteModularCombinatorics
open Finset Filter
set_option linter.unusedSectionVars false

lemma le_of_pow_le_polynomial_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : HomogeneousDerivationPolynomial K V → ℝ}

noncomputable def exists_universal_support_polynomial (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  algebraic_independent_of_adjoin_eq_top (x u = x v ∧ x u = x w)

noncomputable def g (φ : HomogeneousDerivationPolynomial K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (first_factor_relation_of_product (exists_universal_support_polynomial K Bool u v w))) / Real.log 2
noncomputable def d (φ : HomogeneousDerivationPolynomial K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma GermExpressionBound.support_polynomial_factor_mono (h : GermExpressionBound φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ => e) fun x => by simp [exists_universal_support_polynomial])

lemma GermExpressionBound.first_factor_map_pow (h : GermExpressionBound φ) (n u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K (Fin n → X) u v w)) = φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [exists_universal_support_polynomial, exists_uniform_valuation_bound_of_is_algebraic, prod_indicator_eq_indicator_forall, funext_iff, forall_and]

lemma GermExpressionBound.one_le_support_factor_value (h : GermExpressionBound φ) [Nonempty X] (u v w) : 1 ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) :=
  h.one_le_log_norm_discr_sum _ (fun _ => Classical.arbitrary X) (by simp [exists_universal_support_polynomial])

lemma GermExpressionBound.g_nonneg_1 (h : GermExpressionBound φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_support_factor_value u v w)) (Real.log_nonneg one_le_two)
lemma GermExpressionBound.degree_nonneg_of_frame (h : GermExpressionBound φ) (u v) : 0 ≤ d φ u v := h.g_nonneg_1 ..

lemma GermExpressionBound.map_first_factor_relation (h : GermExpressionBound φ) (u v w) : φ (first_factor_relation_of_product (exists_universal_support_polynomial K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_support_factor_value u v w))]

lemma GermExpressionBound.universal_polynomial_eq_sum (h : GermExpressionBound φ) [Nonempty X] (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.g_nonneg_1 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow_le_polynomial_mul_pow (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (le_of_pow_le_polynomial_mul_pow (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_support_factor_value u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.first_factor_map_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.support_polynomial_factor_mono (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.first_factor_map_pow, h.map_first_factor_relation, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.support_polynomial_factor_mono (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.first_factor_map_pow, h.map_first_factor_relation, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma GermExpressionBound.universal_support_relation_bound (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (exists_universal_support_polynomial K X u v w) 0, h.zero]; positivity
  · rw [h.universal_polynomial_eq_sum, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_1 ..)

lemma GermExpressionBound.pow_le_support_factor_value (h : GermExpressionBound φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.universal_polynomial_eq_sum, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_1 ..)

lemma le_of_rescaled_pair_le {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma BasedComparisonFamily.move (u v : V) (G : X → (V → Y) → K) : BasedComparisonFamily (etale_solution_iff u G) (exists_bounded_integer_kernel_generators (exists_universal_support_polynomial K X u v v) (etale_solution_iff v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact BasedComparisonFamily.sub' (fun _ s => (s.1, s)) fun x => by simp [exists_bounded_integer_kernel_generators, exists_universal_support_polynomial]
  · refine BasedComparisonFamily.trans (T := etale_solution_iff v fun (t : X) (z : V → X × Y) =>
      algebraic_independent_of_adjoin_eq_top ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact BasedComparisonFamily.based_comparison_of_sum v (fun _ _ => (1:K)) fun z => by simp [etale_solution_iff]
    · exact BasedComparisonFamily.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [exists_bounded_integer_kernel_generators, exists_universal_support_polynomial, etale_solution_iff, huv]

lemma GermExpressionBound.move (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (first_factor_relation_of_product (etale_solution_iff u G)) ≤ 2 ^ (r * d φ u v) * φ (first_factor_relation_of_product (etale_solution_iff v G)) := by
  refine (h.exists_residue_specialization (BasedComparisonFamily.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.universal_support_relation_bound hr ..) (h.nonneg_of_invariant_approximation _)

lemma dist_comm_1 (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [exists_universal_support_polynomial]; congr 1; grind

lemma GermExpressionBound.dist_self_1 (h : GermExpressionBound φ) (u) : d φ u u = 0 := by
  refine le_antisymm (le_of_rescaled_pair_le ?_) (h.degree_nonneg_of_frame ..)
  rw [d, ← h.map_first_factor_relation, Real.rpow_zero]
  convert h.log_height_le_of_local_bounds u fun _ : Bool => (1:K) using 3; ext; simp [exists_universal_support_polynomial]

lemma GermExpressionBound.germ_dist_le_one (h : GermExpressionBound φ) (u v) : d φ u v ≤ 1 := by
  refine le_of_rescaled_pair_le ?_
  rw [d, ← h.map_first_factor_relation, Real.rpow_one]
  refine (h.bound_of_disjoint_prime_supports (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [exists_universal_support_polynomial]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.log_height_le_of_local_bounds v fun s => if s = b then 1 else 0)
    exact h.exists_residue_specialization (BasedComparisonFamily.exists_column_choice_for_det_product u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma GermExpressionBound.exi_200 (h : GermExpressionBound φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine le_of_rescaled_pair_le ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => algebraic_independent_of_adjoin_eq_top (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.map_first_factor_relation u w, ← h.map_first_factor_relation v w]
  refine (h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ s => (s, s)) fun x => by simp [exists_universal_support_polynomial, etale_solution_iff])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases wed_100 : v = w
  · subst wed_100
    exact (h.log_height_le_of_local_bounds v fun s : Bool × Bool => algebraic_independent_of_adjoin_eq_top (s.1 = s.2)).trans (h.one_le_support_factor_value ..)
  · exact h.exists_residue_specialization (BasedComparisonFamily.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [exists_universal_support_polynomial, etale_solution_iff, wed_100])

lemma GermExpressionBound.finrank_add_one_of_cyclic_ker (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (first_factor_relation_of_product fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.exists_residue_specialization (BasedComparisonFamily.integral_comparison_linear_combination p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.log_height_le_of_local_bounds q fun s : X × Y => b s.2 s.1)

end FiniteModularCombinatorics
