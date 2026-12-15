module
public import Q.ExistsUniformValuationBoundOfIsAlgebra_M38425
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace FiniteModularCombinatorics
open Finset Filter
set_option linter.unusedSectionVars false

lemma le_of_pow_le_polynomial_mul_pow {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : HomogeneousDerivationPolynomial K V → ℝ}

noncomputable def exists_universal_support_polynomial (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  algebraic_independent_of_adjoin_eq_top (x u = x v ∧ x u = x w)

noncomputable def g (φ : HomogeneousDerivationPolynomial K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (first_factor_relation_of_product (exists_universal_support_polynomial K Bool u v w))) / Real.log 2
noncomputable def d (φ : HomogeneousDerivationPolynomial K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma GermExpressionBound.support_polynomial_factor_mono (h : GermExpressionBound φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.fg_adjoin_and_is_transcendence_basis (fun _ => f) fun x => by simp [exists_universal_support_polynomial]

lemma GermExpressionBound.first_factor_map_pow (h : GermExpressionBound φ) (n u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K (Fin n → X) u v w)) = φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_universal_support_polynomial, prod_indicator_eq_indicator_forall, funext_iff, forall_and]

lemma GermExpressionBound.one_le_support_factor_value (h : GermExpressionBound φ) [Nonempty X] (u v w) : 1 ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) :=
  h.one_le_log_norm_discr_sum _ (fun _ => Classical.arbitrary X) (by simp [exists_universal_support_polynomial])

lemma GermExpressionBound.g_nonneg_1 (h : GermExpressionBound φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_support_factor_value (X := Bool) u v w)) (by positivity)
lemma GermExpressionBound.degree_nonneg_of_frame (h : GermExpressionBound φ) (u v) : 0 ≤ d φ u v := h.g_nonneg_1 u v v

lemma GermExpressionBound.map_first_factor_relation (h : GermExpressionBound φ) (u v w) : φ (first_factor_relation_of_product (exists_universal_support_polynomial K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.one_le_support_factor_value (X := Bool) u v w])).symm

private lemma le_of_dyadic_power_comparison {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  le_of_pow_le_polynomial_mul_pow 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma GermExpressionBound.universal_polynomial_eq_sum (h : GermExpressionBound φ) [Nonempty X] (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.support_polynomial_factor_mono hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.g_nonneg_1 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.first_factor_map_pow, h.map_first_factor_relation, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (le_of_dyadic_power_comparison Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (le_of_dyadic_power_comparison Fintype.card_ne_zero (zero_lt_one.trans_le (h.one_le_support_factor_value u v w)) (by positivity)
      q.2 p.1)

lemma GermExpressionBound.universal_support_relation_bound (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show exists_universal_support_polynomial K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.universal_polynomial_eq_sum, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_1 u v w)

lemma GermExpressionBound.pow_le_support_factor_value (h : GermExpressionBound φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (first_factor_relation_of_product (exists_universal_support_polynomial K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.universal_polynomial_eq_sum, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_1 u v w)

lemma le_of_rescaled_pair_le {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma BasedComparisonFamily.move (u v : V) (G : X → (V → Y) → K) : BasedComparisonFamily (etale_solution_iff u G) (exists_bounded_integer_kernel_generators (exists_universal_support_polynomial K X u v v) (etale_solution_iff v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact BasedComparisonFamily.sub' (fun _ p => (p.1, p)) fun z => by simp [exists_bounded_integer_kernel_generators, etale_solution_iff, exists_universal_support_polynomial]
  · exact (BasedComparisonFamily.based_comparison_of_sum v (fun _ _ => 1) (G := fun t z => algebraic_independent_of_adjoin_eq_top ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [etale_solution_iff]).trans
      (BasedComparisonFamily.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [etale_solution_iff, exists_bounded_integer_kernel_generators, exists_universal_support_polynomial, Ne.symm huv])

lemma GermExpressionBound.move (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (first_factor_relation_of_product (etale_solution_iff u G)) ≤ 2 ^ (r * d φ u v) * φ (first_factor_relation_of_product (etale_solution_iff v G)) :=
  (h.exists_residue_specialization (BasedComparisonFamily.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.universal_support_relation_bound hr u v v) (h.nonneg_of_invariant_approximation _)

lemma dist_comm_1 (u v) : d φ u v = d φ v u := by
  unfold d g exists_universal_support_polynomial
  simp only [and_self, eq_comm]

lemma GermExpressionBound.dist_self_1 (h : GermExpressionBound φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.fg_adjoin_and_is_transcendence_basis (fun _ => @id Bool) fun x => by simp [exists_universal_support_polynomial]).trans
    (h.log_height_le_of_local_bounds u fun _ : Bool => (1:K))) (h.one_le_support_factor_value (X := Bool) u u u)]

lemma GermExpressionBound.germ_dist_le_one (h : GermExpressionBound φ) (u v) : d φ u v ≤ 1 := by
  have := h.bound_of_disjoint_prime_supports (G := exists_universal_support_polynomial K Bool u v v)
    (fun b x => algebraic_independent_of_adjoin_eq_top (x u = b) * algebraic_independent_of_adjoin_eq_top (x v = b))
    (fun x => by simp only [exists_universal_support_polynomial, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.exists_residue_specialization (BasedComparisonFamily.exists_column_choice_for_det_product u (fun t => algebraic_independent_of_adjoin_eq_top (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.log_height_le_of_local_bounds v fun t : Bool => algebraic_independent_of_adjoin_eq_top (t = b))
  exact le_of_rescaled_pair_le ((h.map_first_factor_relation u v v).symm.trans_le (by simpa using this))

lemma GermExpressionBound.exi_200 (h : GermExpressionBound φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := algebraic_independent_of_adjoin_eq_top (s = z w)
  have h2 : φ (first_factor_relation_of_product (etale_solution_iff v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.dist_self_1, Real.rpow_zero]; exact h.log_height_le_of_local_bounds v fun p : Bool × Bool => algebraic_independent_of_adjoin_eq_top (p.1 = p.2)
    · exact (h.fg_adjoin_and_is_transcendence_basis (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [exists_universal_support_polynomial, etale_solution_iff, G, Ne.symm hvw]).trans (h.map_first_factor_relation v w w).le
  refine le_of_rescaled_pair_le ((h.map_first_factor_relation u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.fg_adjoin_and_is_transcendence_basis (fun _ b => (b, b)) fun x => by simp [exists_universal_support_polynomial, etale_solution_iff, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma GermExpressionBound.finrank_add_one_of_cyclic_ker (h : GermExpressionBound φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (first_factor_relation_of_product fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.exists_residue_specialization (BasedComparisonFamily.integral_comparison_linear_combination p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.log_height_le_of_local_bounds q fun pr : X × Y => b pr.2 pr.1)))

end FiniteModularCombinatorics
