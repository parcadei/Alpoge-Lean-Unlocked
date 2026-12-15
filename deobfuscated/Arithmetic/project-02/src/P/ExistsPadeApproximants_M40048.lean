import P.WeightedNormMulLe_M80082
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Homogenize

noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
namespace polynomial_evaluation_condition_8
open Polynomial Finset

variable {K : Type*} [Field K]

def prime_polynomial_1 (p : ℕ) : K[X] := ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j

lemma coeff_truncated_log (p m : ℕ) :
    (prime_polynomial_1 p : K[X]).coeff m = if 0 < m ∧ m < p then (m : K)⁻¹ else 0 := by
  simp only [prime_polynomial_1, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_Ioo]

lemma auxiliary_polynomial_nat_degree_le_1 (p : ℕ) : (prime_polynomial_1 p : K[X]).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_truncated_log]
  have : ¬ (0 < m ∧ m < p) := by
    have : p < m := by exact_mod_cast hm
    omega
  simp [this]

def low (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff m) * X ^ m

def high (p : ℕ) (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff (m + p)) * X ^ m

lemma nat_degree_low_le (f : K[X]) (δ : ℕ) : (low f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma high_nat_degree_le (p : ℕ) (f : K[X]) (δ : ℕ) : (high p f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma eq_low_add_pow_mul_high {p δ : ℕ} (f : K[X]) (hδ : δ < p) (hf : f.natDegree ≤ p + δ)
    (hmid : ∀ m, δ < m → m < p → f.coeff m = 0) : f = low f δ + X ^ p * high p f δ := by
  ext m
  simp only [coeff_add, low, high, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow_mul']
  rw [Finset.sum_ite_eq]
  by_cases h1 : m ≤ δ
  · have : ¬ p ≤ m := by omega
    simp [this, mem_range, Nat.lt_succ_iff.mpr h1]
  · by_cases h2 : m < p
    · have : ¬ p ≤ m := by omega
      simp [this, mem_range, hmid m (by omega) h2, h1]
    · have h3 : p ≤ m := by omega
      simp only [h3, if_true]
      rw [Finset.sum_ite_eq]
      by_cases h4 : m - p ≤ δ
      · simp [mem_range, Nat.lt_succ_iff.mpr h4, Nat.sub_add_cancel h3]
        omega
      · have h5 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mem_range, h5]
        omega

variable (K) in
def weighted_root_polynomial (n : ℕ) : K[X] := ∏ j ∈ Icc 1 n, (X + C (j : K))

lemma nat_degree_weighted_root_polynomial_le (n : ℕ) : (weighted_root_polynomial K n).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

lemma weighted_root_polynomial_eval (n : ℕ) (x : K) : (weighted_root_polynomial K n).eval x = ∏ j ∈ Icc 1 n, (x + j) := by
  simp [weighted_root_polynomial, eval_prod]

def indexed_field_term (n : ℕ) (s : Finset ℕ) (k : ℕ) : K :=
  Lagrange.nodalWeight s (fun k : ℕ => (k : K)) k * (weighted_root_polynomial K n).eval (k : K)

variable (K) in
def index_set_polynomial (n : ℕ) (s : Finset ℕ) : K[X] := ∑ k ∈ s, C (indexed_field_term n s k) * X ^ k

lemma coeff_sparse_mul (n : ℕ) (s : Finset ℕ) (g : K[X]) (m : ℕ) (hs : ∀ k ∈ s, k ≤ m) :
    (index_set_polynomial K n s * g).coeff m = ∑ k ∈ s, indexed_field_term n s k * g.coeff (m - k) := by
  simp only [index_set_polynomial, Finset.sum_mul, finset_sum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  exact sum_congr rfl fun k hk => by simp [hs k hk]

section CharP
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma nat_cast_inj_on_lt_char (s : Finset ℕ) (hs : ∀ k ∈ s, k < p) :
    Set.InjOn (fun k : ℕ => (k : K)) s := by
  intro a ha b hb hab
  have := (CharP.natCast_eq_natCast K p).mp hab
  exact Nat.ModEq.eq_of_lt_of_lt this (hs a ha) (hs b hb)

lemma nat_cast_ne_of_gap_lt_char {a b : ℕ} (h1 : a < b) (h2 : b < a + p) : (b : K) ≠ (a : K) := by
  intro h
  have := (CharP.natCast_eq_natCast K p).mp h
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp this.symm
  have := Nat.le_of_dvd (by omega) h3
  omega

lemma weighted_root_coeff_identity (n : ℕ) (s : Finset ℕ) (m : ℕ) (commuting_matrix_polynomial_relation : ∀ k ∈ s, k < p) (hcard : n < s.card)
    (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) * (index_set_polynomial K n s * prime_polynomial_1 p).coeff m =
      (weighted_root_polynomial K n).eval (m : K) := by
  have hinj := nat_cast_inj_on_lt_char (K := K) p s commuting_matrix_polynomial_relation
  have ind_103 : ∀ k ∈ s, (m : K) ≠ (fun k : ℕ => (k : K)) k :=
    fun k hk => nat_cast_ne_of_gap_lt_char (K := K) p (hs k hk).1 (hs k hk).2
  have exists_weighted_homogeneous_monic_relation : (weighted_root_polynomial K n).degree < s.card := by
    have := nat_degree_weighted_root_polynomial_le (K := K) n
    calc (weighted_root_polynomial K n).degree ≤ (weighted_root_polynomial K n).natDegree := degree_le_natDegree
      _ < s.card := by exact_mod_cast (lt_of_le_of_lt this hcard)
  conv_rhs => rw [Lagrange.eq_interpolate hinj exists_weighted_homogeneous_monic_relation]
  rw [Lagrange.eval_interpolate_not_at_node _ ind_103,
    coeff_sparse_mul n s _ m fun k hk => (hs k hk).1.le]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 := hs k hk
  rw [coeff_truncated_log, if_pos (by omega), Nat.cast_sub h1.1.le, indexed_field_term]
  ring

lemma weighted_root_eval_eq_zero {n m : ℕ} (hpn : p = 2 * n + 1) (h1 : n < m) (h2 : m < p) :
    (weighted_root_polynomial K n).eval (m : K) = 0 := by
  rw [weighted_root_polynomial_eval]
  refine prod_eq_zero (i := p - m) (by rw [mem_Icc]; omega) ?_
  rw [← Nat.cast_add, Nat.add_sub_cancel' h2.le, CharP.cast_eq_zero]

lemma weighted_root_eval_zero_ne_zero {n : ℕ} (hpn : p = 2 * n + 1) : (weighted_root_polynomial K n).eval 0 ≠ 0 := by
  rw [weighted_root_polynomial_eval, prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  rw [zero_add, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma sparse_polynomial_nat_degree_le (n N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) : (index_set_polynomial K n s).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (hs k hk)

lemma sparse_polynomial_constant_coeff (n : ℕ) (s : Finset ℕ) : (index_set_polynomial K n s).coeff 0 = if 0 ∈ s then indexed_field_term n s 0 else 0 := by
  simp only [index_set_polynomial, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma nodal_eval_ne_zero_of_gap (s : Finset ℕ) (m : ℕ) (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun k hk => nat_cast_ne_of_gap_lt_char (K := K) p (hs k hk).1 (hs k hk).2

theorem exists_pade_approximants {n : ℕ} (hpn : p = 2 * n + 1) : ∃ (b a r : Fin 2 → K[X]) (κ : K), κ ≠ 0 ∧
    (∀ i : Fin 2, (b i).natDegree ≤ n + i ∧ (a i).natDegree ≤ n + i ∧ (r i).natDegree ≤ n + i ∧
      b i * prime_polynomial_1 p = a i + X ^ p * r i) ∧
    b 1 * a 0 - b 0 * a 1 = C κ * X ^ p := by
  have hn : 1 ≤ n := by have := hp.out.two_le; omega
  set s0 : Finset ℕ := range (n + 1)
  set s1 : Finset ℕ := Icc 1 (n + 1)
  set exi_122 := index_set_polynomial K n s0
  set evr_100 := index_set_polynomial K n s1
  have analytic_polynomial_condition_of_special_linear : exi_122.natDegree ≤ n := sparse_polynomial_nat_degree_le n n s0 fun k hk => by
    simp only [s0, mem_range] at hk; omega
  have hb1 : evr_100.natDegree ≤ n + 1 := sparse_polynomial_nat_degree_le n (n + 1) s1 fun k hk => by
    simp only [s1, mem_Icc] at hk; omega
  have hl := auxiliary_polynomial_nat_degree_le_1 (K := K) p
  have h_lt_1128 : ∀ k ∈ s0, k < p := fun k hk => by simp only [s0, mem_range] at hk; omega
  have h_lt_123 : ∀ k ∈ s1, k < p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
  have hc0 : n < s0.card := by simp [s0]
  have hc1 : n < s1.card := by simp [s1]
  have adjoint_projection_criterion : ∀ m, n < m → m < p → (exi_122 * prime_polynomial_1 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s0, k < m ∧ m < k + p := fun k hk => by simp only [s0, mem_range] at hk; omega
    have key := weighted_root_coeff_identity (K := K) p n s0 m h_lt_1128 hc0 hs
    rw [weighted_root_eval_eq_zero p hpn h1 h2] at key
    exact (mul_eq_zero.mp key).resolve_left (nodal_eval_ne_zero_of_gap p s0 m hs)
  have h_lt_957 : ∀ m, n + 1 < m → m < p → (evr_100 * prime_polynomial_1 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s1, k < m ∧ m < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := weighted_root_coeff_identity (K := K) p n s1 m h_lt_123 hc1 hs
    rw [weighted_root_eval_eq_zero p hpn (by omega) h2] at key
    exact (mul_eq_zero.mp key).resolve_left (nodal_eval_ne_zero_of_gap p s1 m hs)
  have h_ne_zero_55 : (evr_100 * prime_polynomial_1 p).coeff p ≠ 0 := by
    have hs : ∀ k ∈ s1, k < p ∧ p < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := weighted_root_coeff_identity (K := K) p n s1 p h_lt_123 hc1 hs
    rw [CharP.cast_eq_zero] at key
    intro h0
    rw [h0, mul_zero] at key
    exact weighted_root_eval_zero_ne_zero p hpn key.symm
  have e0 := eq_low_add_pow_mul_high (exi_122 * prime_polynomial_1 p) (show n < p by omega)
    ((natDegree_mul_le).trans (by omega)) adjoint_projection_criterion
  have e1 := eq_low_add_pow_mul_high (evr_100 * prime_polynomial_1 p) (show n + 1 < p by omega)
    ((natDegree_mul_le).trans (by omega)) h_lt_957
  set a0 := low (exi_122 * prime_polynomial_1 p) n
  set tendsto_inv_pow_at_top_zero := high p (exi_122 * prime_polynomial_1 p) n
  set a1 := low (evr_100 * prime_polynomial_1 p) (n + 1)
  set r1 := high p (evr_100 * prime_polynomial_1 p) (n + 1)
  set g := exi_122 * r1 - evr_100 * tendsto_inv_pow_at_top_zero
  have dif_105 : evr_100 * a0 - exi_122 * a1 = X ^ p * g := by
    simp only [g]; linear_combination (-evr_100) * e0 + exi_122 * e1
  have exists_weighted_homogeneous_monic_relation : (evr_100 * a0 - exi_122 * a1).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have : a0.natDegree ≤ n := nat_degree_low_le _ _; omega)
    · exact natDegree_mul_le.trans (by have : a1.natDegree ≤ n + 1 := nat_degree_low_le _ _; omega)
  have hg : g = C (g.coeff 0) := by
    by_cases hg0 : g = 0
    · rw [hg0]; simp
    · apply eq_C_of_natDegree_eq_zero
      rw [dif_105, natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at exists_weighted_homogeneous_monic_relation
      omega
  have hκ : g.coeff 0 ≠ 0 := by
    have h_loc_12851 : evr_100.coeff 0 = 0 := by rw [sparse_polynomial_constant_coeff]; simp [s1]
    have h_ne_zero_658 : exi_122.coeff 0 ≠ 0 := by
      rw [sparse_polynomial_constant_coeff, if_pos (by simp [s0]), indexed_field_term]
      refine mul_ne_zero (Lagrange.nodalWeight_ne_zero (nat_cast_inj_on_lt_char p s0 h_lt_1128) (by simp [s0])) ?_
      simpa using weighted_root_eval_zero_ne_zero (K := K) p hpn
    have h_le_4765 : r1.coeff 0 = (evr_100 * prime_polynomial_1 p).coeff p := by
      simp only [r1, high, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]; simp
    simp only [g, coeff_sub, mul_coeff_zero, h_loc_12851, zero_mul, sub_zero, h_le_4765]
    exact mul_ne_zero h_ne_zero_658 h_ne_zero_55
  refine ⟨![exi_122, evr_100], ![a0, a1], ![tendsto_inv_pow_at_top_zero, r1], g.coeff 0, hκ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨analytic_polynomial_condition_of_special_linear, nat_degree_low_le _ _, high_nat_degree_le _ _ _, e0⟩
    · exact ⟨hb1, nat_degree_low_le _ _, high_nat_degree_le _ _ _, e1⟩
  · show evr_100 * a0 - exi_122 * a1 = C (g.coeff 0) * X ^ p
    rw [dif_105, mul_comm]
    exact congrArg (· * X ^ p) hg

end CharP

lemma nat_degree_shift_le (f : K[X]) : (f.comp (X + 1)).natDegree ≤ f.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

lemma homogenize_add_one_pow (p : ℕ) :
    ((X + 1 : K[X]) ^ p).homogenize p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  apply homogenize_eq_of_isHomogeneous
  · simpa using ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).pow p
  · simp

lemma choose_pred_prime_eq_neg_one_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : K) = (-1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : ((p.choose (j + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact hp.out.dvd_choose_self (by omega) hj
    have h2 : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rwa [Nat.sub_add_cancel hp.out.one_lt.le] at this
    rw [h2, Nat.cast_add] at h1
    rw [pow_succ, ← ih (by omega)]
    linear_combination h1

lemma teichmuller_add_one_coeff (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ) * ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k =
      ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k := by
  set z := WittVector.teichmuller p (X - 1 : ℤ[X]) + 1
  have hg : WittVector.ghostComponent 1 z = (X - 1) ^ p + 1 := by
    simp [z, WittVector.ghostComponent_teichmuller]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at hg
  have h0 : z.coeff 0 = X := by
    simp [z, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, h0] at hg
  have h3 : (p : ℤ[X]) * z.coeff 1 = (X - 1) ^ p + 1 - X ^ p := by
    rw [← hg]; simp
  rw [← h3, show (p : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]

lemma aeval_compare_local_sections (hSC : polynomial_relation_condition_84) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    MvPolynomial.aeval ![(X - 1 : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]), 1] (compare_local_sections p) = prime_polynomial_1 p := by
  have log_height_add_le_of_finrank_le := ((hSC p hp2).2 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X] (WittVector.teichmuller p (X - 1)) 1).1
  have t1 : (WittVector.teichmuller p (X - 1 : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X])).coeff 1 = 0 := by
    apply WittVector.teichmuller_coeff_pos; norm_num
  have t2 : (1 : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]).coeff 1 = 0 := by
    apply WittVector.one_coeff_eq_of_pos; norm_num
  rw [t1, t2, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero, zero_add, zero_add] at log_height_add_le_of_finrank_le
  rw [← log_height_add_le_of_finrank_le]
  have is_unit_of_matrix_base_change : WittVector.map (Polynomial.mapRingHom (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)))
      (WittVector.teichmuller p (X - 1 : ℤ[X]) + 1) = WittVector.teichmuller p (X - 1) + 1 := by
    simp [WittVector.map_teichmuller]
  rw [← is_unit_of_matrix_base_change, WittVector.map_coeff]
  ext k
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  set rational_box_approximation_of_definable_1 := ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k
  have hk := teichmuller_add_one_coeff p k
  have hc : ((X - 1 : ℤ[X]) ^ p).coeff k = (-1) ^ (p - k) * (p.choose k : ℤ) := by
    rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  rw [coeff_sub, coeff_add, hc, coeff_one, coeff_X_pow] at hk
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [coeff_truncated_log]
  split_ifs with h
  · obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (show k ≠ 0 by omega) h.2
    have hz : rational_box_approximation_of_definable_1 = (-1) ^ (p - k) * q := by
      rw [if_neg (by omega), if_neg (by omega), hq] at hk
      apply mul_left_cancel₀ hpz
      push_cast at hk ⊢
      linear_combination hk
    have rat_norm_inv_two_le_one : (p - 1).choose (k - 1) = q * k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel (by omega : 1 ≤ k), hq] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [this]; ring)
    have h1 := choose_pred_prime_eq_neg_one_pow (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p (k - 1) (by omega)
    rw [rat_norm_inv_two_le_one] at h1
    push_cast at h1
    apply eq_inv_of_mul_eq_one_left
    rw [hz]
    push_cast
    have h4 : ((-1 : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ^ (p - k)) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show p - k + (k - 1) = p - 1 by omega]
      exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    linear_combination ((-1 : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ^ (p - k)) * h1 + h4
  · have hz : rational_box_approximation_of_definable_1 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hpz
      rw [hk]
      by_cases h0 : k = 0
      · subst h0
        simp [hodd.neg_one_pow, hp.out.ne_zero.symm]
      · by_cases hkp : k = p
        · subst hkp; simp [h0]
        · have : p < k := by omega
          simp [h0, hkp, Nat.choose_eq_zero_of_lt this]
    simp [hz]

lemma comp_add_one_aeval_sub_one (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(X - 1 : K[X]), 1] q).comp (X + 1) = MvPolynomial.aeval ![X, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [add_comp, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mul_comp, hf, MvPolynomial.aeval_X]
    fin_cases i <;> simp

lemma homogenize_shifted_comparison (hSC : polynomial_relation_condition_84) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    compare_local_sections p = ((prime_polynomial_1 p : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]).comp (X + 1)).homogenize p := by
  symm
  apply homogenize_eq_of_isHomogeneous ((hSC p hp2).1)
  rw [← aeval_compare_local_sections hSC p hp2, comp_add_one_aeval_sub_one]

end polynomial_evaluation_condition_8

open polynomial_evaluation_condition_8 Polynomial in
theorem polynomial_evaluation_condition_holds : polynomial_evaluation_condition_8 := by
  intro hSC p _ hp2
  obtain ⟨n, hpn⟩ : ∃ n, p = 2 * n + 1 :=
    ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega⟩
  obtain ⟨b, a, r, κ, hκ, h, dif_105⟩ := exists_pade_approximants (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p hpn
  have hl : ((prime_polynomial_1 p : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]).comp (X + 1)).natDegree ≤ p :=
    (nat_degree_shift_le _).trans (auxiliary_polynomial_nat_degree_le_1 p)
  have hX : ((X + 1 : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]) ^ p).natDegree ≤ p :=
    natDegree_pow_le.trans (by rw [show (X + 1 : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one])
  refine ⟨fun i => ((b i).comp (X + 1)).homogenize (n + i),
    fun i => ((a i).comp (X + 1)).homogenize (n + i), κ, hκ, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := i.isLt
    exact ⟨n + i, isHomogeneous_homogenize _, isHomogeneous_homogenize _, by omega, by omega⟩
  · obtain ⟨hb, ha, hr, e⟩ := h i
    have e' : (b i).comp (X + 1) * (prime_polynomial_1 p).comp (X + 1) =
        (a i).comp (X + 1) + (X + 1) ^ p * (r i).comp (X + 1) := by
      have h2 : (b i * prime_polynomial_1 p).comp (X + 1) = (a i + X ^ p * r i).comp (X + 1) := by rw [e]
      rwa [mul_comp, add_comp, mul_comp, X_pow_comp] at h2
    rw [homogenize_shifted_comparison hSC p hp2]
    refine ⟨-((r i).comp (X + 1)).homogenize (n + i), ?_⟩
    rw [← homogenize_one, ← homogenize_mul _ _ (by simp) ((nat_degree_shift_le _).trans ha),
      ← homogenize_mul _ _ ((nat_degree_shift_le _).trans hb) hl, add_comm (n + (i : ℕ)) p,
      ← homogenize_sub, ← homogenize_add_one_pow, mul_neg, ← homogenize_mul _ _ hX
        ((nat_degree_shift_le _).trans hr), ← homogenize_neg]
    congr 1
    linear_combination (-1 : (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)[X]) * e'
  · obtain ⟨analytic_polynomial_condition_of_special_linear, ha0, -, -⟩ := h 0
    obtain ⟨hb1, harnack_imaginary_part, -, -⟩ := h 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at analytic_polynomial_condition_of_special_linear ha0 hb1 harnack_imaginary_part ⊢
    rw [← homogenize_mul _ _ ((nat_degree_shift_le _).trans hb1)
        ((nat_degree_shift_le _).trans ha0),
      ← homogenize_mul _ _ ((nat_degree_shift_le _).trans analytic_polynomial_condition_of_special_linear)
        ((nat_degree_shift_le _).trans harnack_imaginary_part),
      show n + 1 + n = p by omega, show n + (n + 1) = p by omega, ← homogenize_sub,
      ← homogenize_add_one_pow, ← homogenize_C_mul]
    congr 1
    have h2 : (b 1 * a 0 - b 0 * a 1).comp (X + 1) = (C κ * X ^ p).comp (X + 1) := by rw [dif_105]
    rwa [sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_pow_comp] at h2

end w_arith.Flat.LieFactorIsomorphism
