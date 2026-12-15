import P.PolynomialProductBound_M51124

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

theorem log_le_twice_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem log_ratio_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (blo_104 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (h_le_6852 : (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ inv_forty_mul_sixth_power k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at blo_104; norm_num at blo_104 ⊢; linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ val_151
  have h_loc_4224 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ val_151 (by norm_num)
  have h_loc_5938 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ val_151 (by norm_num)
  have h_loc_15552 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ val_151 (show 1 ≤ 8 by norm_num)
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have h_loc_17958 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have uniform_intermediate_valuation_condition_1 : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left h_loc_5938 h_ne_zero_368]
  have hm0 : 1 ≤ m := by linarith
  have h_mem_2078 : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have analytic_condition_12 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have aev_102 : (diagonal_homeomorph k : ℝ) = 4 * k := by unfold diagonal_homeomorph; push_cast; ring
  have h_ne_zero_699 : 0 < (diagonal_homeomorph k : ℝ) * J := by rw [aev_102]; exact mul_pos (by linarith) (by linarith)
  have hW : (diagonal_homeomorph k : ℝ) * J ≤ J * J := by
    rw [aev_102]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((diagonal_homeomorph k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((diagonal_homeomorph k : ℝ) * J) ^ 10) := Real.log_le_log tan_101 h_le_6852
      _ = Real.log 2 + 10 * Real.log ((diagonal_homeomorph k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ h_ne_zero_699.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((diagonal_homeomorph k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((diagonal_homeomorph k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log h_ne_zero_699 hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_le_twice_sqrt (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have abv_100 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [analytic_condition_12]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h_loc_9582 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold inv_forty_mul_sixth_power
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h_loc_9582 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem polynomial_size_log_bounds {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < packing_parameter_bound_1 n k) :
    J / packing_parameter_bound_1 n k ≤ polynomial_size_bound_of_real_parameter n k q J * Real.log q ∧ (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ J / packing_parameter_bound_1 n k + Real.log q := by
  have h0 : 0 ≤ J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) := div_nonneg blo_104 (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) * Real.log q = J / packing_parameter_bound_1 n k := by
    field_simp
  unfold polynomial_size_bound_of_real_parameter
  constructor
  · calc J / packing_parameter_bound_1 n k = J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / packing_parameter_bound_1 n k + Real.log q := by rw [add_mul, he, one_mul]

theorem div_mul_scale_cancel {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / diagonal_homeomorph k * (diagonal_homeomorph k * J) = x * J := by
  have : (0 : ℝ) < diagonal_homeomorph k := by unfold diagonal_homeomorph; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem diagonal_scale_cancel_quarter {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (diagonal_homeomorph k : ℝ)) * (diagonal_homeomorph k * J) = J / 4 := by
  have : (0 : ℝ) < diagonal_homeomorph k := by unfold diagonal_homeomorph; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem le_diagonal_factor_mul {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (blo_104 : 0 ≤ J) : J ≤ diagonal_homeomorph k * J :=
  le_mul_of_one_le_left blo_104 (by unfold diagonal_homeomorph; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem derivation_product_eq_log {U : ℤ} (h : 0 < U) : derivation_finset_prod U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [derivation_finset_prod, abs_of_pos (by linarith), max_eq_right h1]

theorem mul_log_le_of_pow_le {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ derivation_finset_prod U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [derivation_finset_prod, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem log_size_le_of_nat_abs_le {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    derivation_finset_prod y ≤ i * Real.log q := by
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le tangent_size_one_of_height_axioms (by exact_mod_cast h)
  rw [derivation_finset_prod, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem abs_le_pow_of_log_bound {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : derivation_finset_prod x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (derivation_finset_prod x) := by
    rw [derivation_finset_prod, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos tan_101 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (derivation_finset_prod x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem abs_le_exp_of_log_bound {c : ℤ} {integral_transform_congruence : ℕ} {J : ℝ} (one_sub_commutes_ad : 0 < integral_transform_congruence) (h : (integral_transform_congruence : ℝ) * derivation_finset_prod c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / integral_transform_congruence) := by
  have h1 : derivation_finset_prod c ≤ J / integral_transform_congruence := by
    rw [le_div_iff₀ (by exact_mod_cast one_sub_commutes_ad)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (derivation_finset_prod c) := by
    rw [derivation_finset_prod, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (derivation_finset_prod c) := h2
    _ ≤ Real.exp (J / integral_transform_congruence) := Real.exp_le_exp.2 h1

theorem support_card_le_of_total_degree_2 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem abs_eval_le_of_weight_bound {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {integral_transform_congruence : ℕ} {J : ℝ} (one_sub_commutes_ad : 0 < integral_transform_congruence)
    (hc : ∀ a, (integral_transform_congruence : ℝ) * derivation_finset_prod (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / integral_transform_congruence) * B ^ weighted_degree w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (abs_le_exp_of_log_bound one_sub_commutes_ad (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ weighted_degree w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem nat_log_pow_bounds {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem mul_sub_le_of_le {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (blo_104 : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ diagonal_homeomorph k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (blo_104.trans (le_diagonal_factor_mul hk blo_104))

theorem nat_mul_scale_le {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem polynomial_size_log_bound {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < packing_parameter_bound_1 n k) (hη : Real.log q ≤ inv_forty_mul_sixth_power k * J) :
    (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ level_operator_weight n k * (diagonal_homeomorph k * J) := by
  have h := (polynomial_size_log_bounds (n := n) (k := k) (q := q) hL blo_104 hr).2
  rw [level_operator_weight, div_mul_scale_cancel hk]
  have : (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * J = J / packing_parameter_bound_1 n k + inv_forty_mul_sixth_power k * J := by ring
  linarith

theorem packing_log_bound {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (blo_104 : 0 ≤ J)
    (hr : (0 : ℝ) < packing_parameter_bound_1 n k) {x : ℤ} {t : ℝ} (h : derivation_finset_prod x ≤ t * J) :
    derivation_finset_prod x ≤ ((polynomial_size_bound_of_real_parameter n k q J * ⌈(packing_parameter_bound_1 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (packing_parameter_bound_1 n k : ℝ) * t ≤ ⌈(packing_parameter_bound_1 n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (polynomial_size_log_bounds (n := n) (k := k) (q := q) hL blo_104 hr).1
  have h3 : t * J = ((packing_parameter_bound_1 n k : ℝ) * t) * (J / packing_parameter_bound_1 n k) := by field_simp
  calc derivation_finset_prod x ≤ t * J := h
    _ = ((packing_parameter_bound_1 n k : ℝ) * t) * (J / packing_parameter_bound_1 n k) := h3
    _ ≤ (⌈(packing_parameter_bound_1 n k : ℝ) * t⌉₊ : ℝ) * (J / packing_parameter_bound_1 n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg blo_104 hr.le)
    _ ≤ (⌈(packing_parameter_bound_1 n k : ℝ) * t⌉₊ : ℝ) * (polynomial_size_bound_of_real_parameter n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((polynomial_size_bound_of_real_parameter n k q J * ⌈(packing_parameter_bound_1 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem log_radix_mul_le {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_le_1487 : derivation_finset_prod U ≤ J / 4) (h_loc_23428 : Q' * Real.log q ≤ J) (blo_104 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (diagonal_homeomorph k : ℝ)) * (diagonal_homeomorph k * J) ∧
    (Q' : ℝ) * (derivation_finset_prod U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ diagonal_homeomorph k * J := by
  obtain ⟨h1, h2⟩ := nat_log_pow_bounds hq hU
  have a1 := mul_log_le_of_pow_le (by omega) h1
  have a2 := log_size_le_of_nat_abs_le (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [diagonal_scale_cancel_quarter hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (derivation_finset_prod U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := h_loc_23428
    _ ≤ diagonal_homeomorph k * J := le_diagonal_factor_mul hk blo_104

theorem log_digit_count_le {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (h_le_1487 : derivation_finset_prod U ≤ J / 4) (hη : Real.log q ≤ inv_forty_mul_sixth_power k * J) (blo_104 : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + inv_forty_mul_sixth_power k) / diagonal_homeomorph k * (diagonal_homeomorph k * J) ∧
    (Q' : ℝ) * (derivation_finset_prod (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J := by
  obtain ⟨h1, h2⟩ := nat_log_pow_bounds hq hU
  have a1 := mul_log_le_of_pow_le (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mul_sub_le_of_le hk blo_104
    (log_size_le_of_nat_abs_le (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [div_mul_scale_cancel hk]
  push_cast
  have : (1 / 4 + inv_forty_mul_sixth_power k) * J = J / 4 + inv_forty_mul_sixth_power k * J := by ring
  linarith

theorem abs_radix_quotient_le {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have lie_103 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg lie_103 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem log_polynomial_size_succ_le {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (blo_104 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < packing_parameter_bound_1 n k) (hη : Real.log q ≤ inv_forty_mul_sixth_power k * J) :
    ((polynomial_size_bound_of_real_parameter n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) / diagonal_homeomorph k * (diagonal_homeomorph k * J) ∧
    (Q' : ℝ) * (derivation_finset_prod (((q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((polynomial_size_bound_of_real_parameter n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J := by
  obtain ⟨h1, -⟩ := nat_log_pow_bounds hq hU
  have h2 := (polynomial_size_log_bounds (n := n) (k := k) (q := q) hL blo_104 hr).2
  refine ⟨?_, mul_sub_le_of_le hk blo_104
    (log_size_le_of_nat_abs_le (by omega) (abs_radix_quotient_le (by omega) hU _ _ h1))⟩
  rw [div_mul_scale_cancel hk]
  push_cast
  have : (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) * J = J / packing_parameter_bound_1 n k + 2 * (inv_forty_mul_sixth_power k * J) := by ring
  linarith

theorem weighted_polynomial_size_estimate {ι : Type} [Fintype ι] {n k Q' integral_transform_congruence q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (blo_104 : 0 ≤ J) (hr : (0 : ℝ) < packing_parameter_bound_1 n k)
    (hIQ : (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ level_operator_weight n k * (diagonal_homeomorph k * J))
    (h_mem_811 : (Q' : ℝ) * k ^ 2 ≤ J) (h_loc_969 : Q' + 1 ≤ integral_transform_congruence) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, derivation_finset_prod (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (h_loc_11949 : has_negligible_height k integral_transform_congruence J U) (hU : 0 < eval z U) :
    ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (weighted_degree (exists_integral_lift_of_integer n k τ) U : ℝ) * level_operator_weight n k * (diagonal_homeomorph k * J) ∧
    (Q' : ℝ) * (derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J := by
  refine ⟨nat_mul_scale_le hIQ, ?_⟩
  have tan_101 : 0 < q := by omega
  have h_monic_15 : (0 : ℝ) < q := by exact_mod_cast tan_101
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have one_sub_commutes_ad : 0 < integral_transform_congruence := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ polynomial_size_bound_of_real_parameter n k q J := one_le_pow₀ (by exact_mod_cast tan_101)
  have h_loc_14058 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ polynomial_size_bound_of_real_parameter n k q J) ^ exists_integral_lift_of_integer n k τ l := by
    intro l
    rw [← pow_mul]
    exact abs_le_pow_of_log_bound tan_101 (packing_log_bound hL blo_104 hr (hz l))
  have h1 := abs_eval_le_of_weight_bound U z (exists_integral_lift_of_integer n k τ) hB h_loc_14058 one_sub_commutes_ad h_loc_11949.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (support_card_le_of_total_degree_2 U h_loc_11949.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have h_loc_10601 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ polynomial_size_bound_of_real_parameter n k q J) ^ weighted_degree (exists_integral_lift_of_integer n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos h_monic_15 _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ polynomial_size_bound_of_real_parameter n k q J) ^ weighted_degree (exists_integral_lift_of_integer n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / integral_transform_congruence + ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / integral_transform_congruence) * ((q : ℝ) ^ polynomial_size_bound_of_real_parameter n k q J) ^ weighted_degree (exists_integral_lift_of_integer n k τ) U)) := Real.log_le_log h_loc_10601 h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / integral_transform_congruence + ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos h_monic_15 _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := nat_log_pow_bounds hq hU
  have h5 := mul_log_le_of_pow_le tan_101 h4
  rw [derivation_product_eq_log hU] at h5
  have abv_100 : derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    log_size_le_of_nat_abs_le tan_101 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have h_loc_9734 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h_loc_9582 : (Q' : ℝ) * (J / integral_transform_congruence) ≤ J := by
    have h_loc_16099 : (0 : ℝ) < integral_transform_congruence := by exact_mod_cast one_sub_commutes_ad
    have : (Q' : ℝ) ≤ integral_transform_congruence := by exact_mod_cast (show Q' ≤ integral_transform_congruence by omega)
    calc (Q' : ℝ) * (J / integral_transform_congruence) ≤ integral_transform_congruence * (J / integral_transform_congruence) := mul_le_mul_of_nonneg_right this (div_nonneg blo_104 h_loc_16099.le)
      _ = J := by field_simp
  have h_loc_102 : derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / integral_transform_congruence := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (derivation_finset_prod ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((polynomial_size_bound_of_real_parameter n k q J * weighted_degree (exists_integral_lift_of_integer n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / integral_transform_congruence) :=
        mul_le_mul_of_nonneg_left h_loc_102 (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / integral_transform_congruence) := by ring
    _ ≤ J + J := add_le_add h_mem_811 h_loc_9582
    _ ≤ diagonal_homeomorph k * J := by unfold diagonal_homeomorph; push_cast; nlinarith

theorem polynomial_degree_condition_holds_11 : polynomial_degree_condition_58 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ integral_transform_congruence Q' J z ρ u g τ γ q blo_104 hQ hC hq h_le_6852 l
  have hk : 1 ≤ k := by omega
  have tangent_size_one_of_height_axioms := hq.one_lt
  obtain ⟨hL, hη, h_loc_23428, h_mem_811, h_loc_16021⟩ := log_ratio_bounds hk blo_104 tangent_size_one_of_height_axioms h_le_6852
  have hr : (0 : ℝ) < packing_parameter_bound_1 n k := by
    unfold packing_parameter_bound_1; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := polynomial_size_log_bound (n := n) hk hL h_loc_16021.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨nat_mul_scale_le (a := polynomial_size_bound_of_real_parameter n k q J) (b := exists_integral_lift_of_integer n k τ l) hIQ,
      mul_sub_le_of_le hk h_loc_16021.le (packing_log_bound hL h_loc_16021.le hr (hz l).1)⟩
  · refine ⟨hIQ, mul_sub_le_of_le hk h_loc_16021.le ?_⟩
    show derivation_finset_prod 1 ≤ (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q
    have : derivation_finset_prod 1 = 0 := by simp [derivation_finset_prod]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨h_loc_11949, -, hpos, h_le_1487⟩ := hU f
    fin_cases a
    · exact log_radix_mul_le (U := eval z (u j f)) hk tangent_size_one_of_height_axioms hpos h_le_1487 h_loc_23428 h_loc_16021.le
    · exact weighted_polynomial_size_estimate (U := u j f) hk tangent_size_one_of_height_axioms hι hL h_loc_16021.le hr hIQ h_mem_811 hQ (fun l => (hz l).1) h_loc_11949 hpos
    · exact log_digit_count_le (U := eval z (u j f)) hk tangent_size_one_of_height_axioms hpos h_le_1487 hη h_loc_16021.le (polynomial_size_bound_of_real_parameter n k q J)
    · exact log_polynomial_size_succ_le (U := eval z (u j f)) hk tangent_size_one_of_height_axioms hpos h_loc_16021.le hL hr hη

end w_arith.E.finsupp_integer_weight_compatibility
