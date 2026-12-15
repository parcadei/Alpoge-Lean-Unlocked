import P.ExistsHomogeneousExtension_M44798

noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma polynomial_index_bound_pos (hk : 1 ≤ k) : (0 : ℝ) < polynomial_index_bound_2 k := by
  unfold polynomial_index_bound_2; exact_mod_cast (show 0 < 4 * k by omega)

private lemma monomial_count_pos (hk : 1 ≤ k) : (0 : ℝ) < monomial_count_1 n k := by
  unfold monomial_count_1; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma log_base_and_scaled_log_bounds {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (blo_104 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_le_6852 : (q : ℝ) ≤ 2 * (polynomial_index_bound_2 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ degree_constant_2 k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at blo_104; linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ val_151
  have h_loc_4224 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ val_151 (by norm_num)
  have h_loc_5938 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ val_151 (by norm_num)
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_loc_17958 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have uniform_intermediate_valuation_condition_1 : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left h_loc_5938 h_ne_zero_368]
  have hm1 : 1 ≤ m := by nlinarith
  have h_mem_2078 : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have analytic_condition_12 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have aev_102 : (polynomial_index_bound_2 k : ℝ) = 4 * k := by unfold polynomial_index_bound_2; push_cast; ring
  have h_ne_zero_699 : 0 < (polynomial_index_bound_2 k : ℝ) * J := mul_pos (polynomial_index_bound_pos hk) (by linarith)
  have hW : (polynomial_index_bound_2 k : ℝ) * J ≤ J * J := by
    rw [aev_102]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have tan_101 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((polynomial_index_bound_2 k : ℝ) * J) ^ 10) := Real.log_le_log tan_101 h_le_6852
      _ = Real.log 2 + 10 * Real.log ((polynomial_index_bound_2 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_ne_zero_699.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := log_le_two_mul_sqrt (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have abv_100 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * analytic_condition_12
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [degree_constant_2, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma log_rounding_bounds {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < monomial_count_1 n k) :
    J / monomial_count_1 n k ≤ discretization_size n k q J * Real.log q ∧
      (discretization_size n k q J : ℝ) * Real.log q ≤ J / monomial_count_1 n k + Real.log q := by
  have h0 : 0 ≤ J / ((monomial_count_1 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((monomial_count_1 n k : ℝ) * Real.log q) * Real.log q = J / monomial_count_1 n k := by
    field_simp
  unfold discretization_size
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((monomial_count_1 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / monomial_count_1 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma abs_int_cast_le_exp (x : ℤ) : |(x : ℝ)| ≤ Real.exp (w_arith.derivation_finset_prod x) := by
  rw [w_arith.derivation_finset_prod, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma derivation_product_eq_log {U : ℤ} (h : 0 < U) : w_arith.derivation_finset_prod U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [w_arith.derivation_finset_prod, abs_of_pos (by linarith), max_eq_right h1]

private lemma mul_log_le_of_pow_le {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ w_arith.derivation_finset_prod U := by
  rw [w_arith.derivation_finset_prod, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma log_size_le_of_nat_abs_le {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    w_arith.derivation_finset_prod y ≤ i * Real.log q := by
  rw [w_arith.derivation_finset_prod, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma nat_log_pow_bounds {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma support_card_le_of_total_degree_1 (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma abs_eval_le_of_coeff_bound_1 (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {integral_transform_congruence : ℕ} {J : ℝ} (one_sub_commutes_ad : 0 < integral_transform_congruence)
    (hc : ∀ a, (integral_transform_congruence : ℝ) * w_arith.derivation_finset_prod (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / integral_transform_congruence) * B ^ weighted_degree_2 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : w_arith.derivation_finset_prod (U.coeff d) ≤ J / integral_transform_congruence := by
    rw [le_div_iff₀ (by exact_mod_cast one_sub_commutes_ad)]; linarith [hc d]
  refine mul_le_mul ((abs_int_cast_le_exp _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ weighted_degree_2 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma log_monomial_count_estimate {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < monomial_count_1 n k) {x : ℤ} {t : ℝ} (h : w_arith.derivation_finset_prod x ≤ t * J) :
    w_arith.derivation_finset_prod x ≤ ((discretization_size n k q J * ⌈(monomial_count_1 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (log_rounding_bounds (n := n) (k := k) (q := q) hL blo_104 hr).1
  calc w_arith.derivation_finset_prod x ≤ t * J := h
    _ = ((monomial_count_1 n k : ℝ) * t) * (J / monomial_count_1 n k) := by field_simp
    _ ≤ (⌈(monomial_count_1 n k : ℝ) * t⌉₊ : ℝ) * (discretization_size n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma index_bound_rescaling (hk : 1 ≤ k) (x J : ℝ) :
    x / polynomial_index_bound_2 k * (polynomial_index_bound_2 k * J) = x * J ∧
      1 / (4 * (polynomial_index_bound_2 k : ℝ)) * (polynomial_index_bound_2 k * J) = J / 4 := by
  have := polynomial_index_bound_pos hk
  constructor <;> field_simp

private lemma le_polynomial_index_bound_mul (hk : 1 ≤ k) {J : ℝ} (blo_104 : 0 ≤ J) : J ≤ polynomial_index_bound_2 k * J :=
  le_mul_of_one_le_left blo_104 (by unfold polynomial_index_bound_2; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma scaled_sub_le_index_bound {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (blo_104 : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ polynomial_index_bound_2 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (blo_104.trans (le_polynomial_index_bound_mul hk blo_104))

private lemma nat_mul_scale_le {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma log_index_mul_log_le {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (blo_104 : 0 ≤ J) (hr : (0 : ℝ) < monomial_count_1 n k) (hη : Real.log q ≤ degree_constant_2 k * J) :
    (discretization_size n k q J : ℝ) * Real.log q ≤ degree_weight_1 n k * (polynomial_index_bound_2 k * J) := by
  have h := (log_rounding_bounds (n := n) (k := k) (q := q) hL blo_104 hr).2
  rw [degree_weight_1, (index_bound_rescaling hk _ _).1]
  linarith [show (1 / (monomial_count_1 n k : ℝ) + degree_constant_2 k) * J =
    J / monomial_count_1 n k + degree_constant_2 k * J by ring]

private lemma nat_log_mul_log_le {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_le_1487 : w_arith.derivation_finset_prod U ≤ J / 4) (h_loc_23428 : Q' * Real.log q ≤ J) (blo_104 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (polynomial_index_bound_2 k : ℝ)) * (polynomial_index_bound_2 k * J) ∧
      (Q' : ℝ) * (w_arith.derivation_finset_prod U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ polynomial_index_bound_2 k * J := by
  obtain ⟨h1, h2⟩ := nat_log_pow_bounds hq hU
  have a1 := mul_log_le_of_pow_le (by omega) h1
  have a2 := log_size_le_of_nat_abs_le (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(index_bound_rescaling hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (w_arith.derivation_finset_prod U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_loc_23428
    _ ≤ polynomial_index_bound_2 k * J := le_polynomial_index_bound_mul hk blo_104

private lemma nat_log_succ_mul_log_le {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (h_le_1487 : w_arith.derivation_finset_prod U ≤ J / 4) (hη : Real.log q ≤ degree_constant_2 k * J) (blo_104 : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + degree_constant_2 k) / polynomial_index_bound_2 k * (polynomial_index_bound_2 k * J) ∧
      (Q' : ℝ) * (w_arith.derivation_finset_prod (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomial_index_bound_2 k * J := by
  obtain ⟨h1, h2⟩ := nat_log_pow_bounds hq hU
  have a1 := mul_log_le_of_pow_le (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, scaled_sub_le_index_bound hk blo_104
    (log_size_le_of_nat_abs_le (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(index_bound_rescaling hk _ _).1]
  push_cast
  linarith [show (1 / 4 + degree_constant_2 k) * J = J / 4 + degree_constant_2 k * J by ring]

private lemma abs_pow_remainder_quotient_le {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma log_index_succ_mul_log_le {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (blo_104 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < monomial_count_1 n k)
    (hη : Real.log q ≤ degree_constant_2 k * J) :
    ((discretization_size n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (monomial_count_1 n k : ℝ) + 2 * degree_constant_2 k) / polynomial_index_bound_2 k * (polynomial_index_bound_2 k * J) ∧
      (Q' : ℝ) * (w_arith.derivation_finset_prod (((q : ℤ) ^ discretization_size n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ discretization_size n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((discretization_size n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ polynomial_index_bound_2 k * J := by
  obtain ⟨h1, -⟩ := nat_log_pow_bounds hq hU
  have h2 := (log_rounding_bounds (n := n) (k := k) (q := q) hL blo_104 hr).2
  refine ⟨?_, scaled_sub_le_index_bound hk blo_104
    (log_size_le_of_nat_abs_le (by omega) (abs_pow_remainder_quotient_le hU _ _ h1))⟩
  rw [(index_bound_rescaling hk _ _).1]
  push_cast
  linarith [show (1 / (monomial_count_1 n k : ℝ) + 2 * degree_constant_2 k) * J =
    J / monomial_count_1 n k + 2 * (degree_constant_2 k * J) by ring]

private lemma scaled_log_index_bound {Q' integral_transform_congruence q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < monomial_count_1 n k)
    (hI : (discretization_size n k q J : ℝ) * Real.log q ≤ degree_weight_1 n k * (polynomial_index_bound_2 k * J))
    (h_mem_811 : (Q' : ℝ) * k ^ 2 ≤ J) (h_loc_969 : Q' + 1 ≤ integral_transform_congruence) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, w_arith.derivation_finset_prod (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_loc_11949 : w_arith.has_negligible_height k integral_transform_congruence J U)
    (hU : 0 < eval z U) :
    ((discretization_size n k q J * weighted_degree_2 (weighted_coordinate_degree n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (weighted_degree_2 (weighted_coordinate_degree n k τ) U : ℝ) * degree_weight_1 n k * (polynomial_index_bound_2 k * J) ∧
      (Q' : ℝ) * (w_arith.derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((discretization_size n k q J * weighted_degree_2 (weighted_coordinate_degree n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        polynomial_index_bound_2 k * J := by
  refine ⟨nat_mul_scale_le hI, ?_⟩
  set I := discretization_size n k q J
  set E := weighted_degree_2 (weighted_coordinate_degree n k τ) U
  have tan_101 : 0 < q := by omega
  have h_monic_15 : (0 : ℝ) < q := by exact_mod_cast tan_101
  have one_sub_commutes_ad : 0 < integral_transform_congruence := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have h_loc_14058 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ weighted_coordinate_degree n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos h_monic_15 _), Real.log_pow]
    exact (abs_int_cast_le_exp _).trans (Real.exp_le_exp.2 (log_monomial_count_estimate hL blo_104 hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (support_card_le_of_total_degree_1 U h_loc_11949.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have h_loc_10601 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((abs_eval_le_of_coeff_bound_1 U z _ hB h_loc_14058 one_sub_commutes_ad h_loc_11949.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / integral_transform_congruence + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log h_loc_10601 h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := mul_log_le_of_pow_le tan_101 (nat_log_pow_bounds hq hU).1
  rw [derivation_product_eq_log hU] at h5
  have abv_100 : w_arith.derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_size_le_of_nat_abs_le tan_101 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have h_loc_9582 : (Q' : ℝ) * (J / integral_transform_congruence) ≤ J := by
    have h_loc_16099 : (0 : ℝ) < integral_transform_congruence := by exact_mod_cast one_sub_commutes_ad
    calc (Q' : ℝ) * (J / integral_transform_congruence) ≤ integral_transform_congruence * (J / integral_transform_congruence) := by gcongr; exact_mod_cast (by omega : Q' ≤ integral_transform_congruence)
      _ = J := by field_simp
  have h_loc_102 : w_arith.derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / integral_transform_congruence := by
    rw [sq]; linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / integral_transform_congruence) := mul_le_mul_of_nonneg_left h_loc_102 (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add h_mem_811 h_loc_9582
    _ ≤ polynomial_index_bound_2 k * J := by unfold polynomial_index_bound_2; push_cast; nlinarith

theorem polynomial_family_parameter_extension (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {integral_transform_congruence Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (blo_104 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ integral_transform_congruence) (hC : w_arith.ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ) (hq : q.Prime)
    (h_le_6852 : (q : ℝ) ≤ 2 * (polynomial_index_bound_2 k * J) ^ 10) (l : tower_index ι φ s) :
    auxiliary_index_weight n k q J τ z u l * Real.log q ≤ tower_coordinate_data n k τ u l * (polynomial_index_bound_2 k * J) ∧
      Q' * (w_arith.derivation_finset_prod (tower_coordinates n k q J z u l) - auxiliary_index_weight n k q J τ z u l * Real.log q) ≤
        polynomial_index_bound_2 k * J := by
  have hk : 1 ≤ k := by omega
  have tangent_size_one_of_height_axioms := hq.one_lt
  obtain ⟨hL, hη, h_loc_23428, h_mem_811, h_loc_16021⟩ := log_base_and_scaled_log_bounds hk blo_104 tangent_size_one_of_height_axioms h_le_6852
  have hr : (0 : ℝ) < monomial_count_1 n k := monomial_count_pos hk
  have hI := log_index_mul_log_le (n := n) hk hL h_loc_16021.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨nat_mul_scale_le hI,
      scaled_sub_le_index_bound hk h_loc_16021.le (log_monomial_count_estimate hL h_loc_16021.le hr (hz l).1)⟩
  · refine ⟨hI, scaled_sub_le_index_bound hk h_loc_16021.le ?_⟩
    simp only [tower_coordinates, w_arith.derivation_finset_prod, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨h_loc_11949, -, hpos, h_le_1487⟩ := (hu j j.2).1 f
    fin_cases a
    · exact nat_log_mul_log_le hk tangent_size_one_of_height_axioms hpos h_le_1487 h_loc_23428 h_loc_16021.le
    · exact scaled_log_index_bound hk tangent_size_one_of_height_axioms hι hL h_loc_16021.le hr hI h_mem_811 hQ (fun l => (hz l).1) h_loc_11949 hpos
    · exact nat_log_succ_mul_log_le hk tangent_size_one_of_height_axioms hpos h_le_1487 hη h_loc_16021.le _
    · exact log_index_succ_mul_log_le hk tangent_size_one_of_height_axioms hpos h_loc_16021.le hL hr hη

end ExplicitBounds_1.polynomial_lifting_property
