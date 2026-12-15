module

public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section

namespace w_arith.V.EffectiveForm_1.Pol_100

variable {G H K : ℕ → ℕ}

private lemma twice_succ_le_window (hG : Num_100 G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma maj_100 (hG : Num_100 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := twice_succ_le_window hG x; simp only [id]; omega) h b

private lemma le_iterate_of_growth (hG : Num_100 G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using maj_100 hG hn b

private lemma two_pow_le_iterate_add_one (hG : Num_100 G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := twice_succ_le_window hG (G^[k] b)
    omega

private lemma common_iterate_bound (hG : Num_100 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (two_pow_le_iterate_add_one hG 99 b))

private lemma prime_power_window_iterate_jump (hG : Num_100 G) {n : ℕ} (hn : 1 ≤ n) : Num_100 G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (le_iterate_of_growth hG hn b)⟩

private lemma iterate_le_jump (hG : Num_100 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ jump_1 G b :=
  maj_100 hG (common_iterate_bound hG hi b) b

private lemma le_jump_of_two_iterate_bounds (hG : Num_100 G) (b : ℕ) : G b ≤ jump_1 G b := by
  simpa using iterate_le_jump hG (i := 0) (Nat.zero_le 9) b

private lemma prime_power_window_jump (hG : Num_100 G) : Num_100 (jump_1 G) :=
  ⟨fun a _ hab => (maj_100 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (le_jump_of_two_iterate_bounds hG b)⟩

private lemma iterate_mono_1 (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma jump_mono (hK : Num_100 K) (h : ∀ b, H b ≤ K b) (b : ℕ) : jump_1 H b ≤ jump_1 K b :=
  (iterate_mono_1 hK.1 h _ b).trans (maj_100 hK (iterate_mono_1 hK.1 h 99 b) b)

private lemma lift_iterate_of_prime_power_window (hG : Num_100 G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨prime_power_window_iterate_jump hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem integral_field_principle : integral_intermediate_field_condition_4 := by
  intro alg_size_arithmetic exists_bounded_rational_representation count dependent h_arg_13915 aeval_graph_eq_zero h_arg_332 cramer h_arg_14786 quot span simple deriv norm
    h_arg_3424 specialize_to_univariate_1 etale integral_extension_condition_iterate_jump exists_monic_relation_with_degree_bounds_1 integral exists_relation_nonzero_mod_residue G G' blo_104
  obtain ⟨hG, hTop⟩ := blo_104
  have hJ1 := prime_power_window_jump hG
  have hJ2 := prime_power_window_jump hJ1
  have h_loc_9832 := lift_iterate_of_prime_power_window hG
  have h_loc_24614 := lift_iterate_of_prime_power_window hJ2
  have h_le_5737 : ∀ j ≤ 9, ∀ i, theta_locus_at 1 G^[99 ^ j] (jump_1 (jump_1 G))^[99 ^ i] := fun j hj i =>
    ⟨prime_power_window_iterate_jump hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (jump_mono hJ1 (iterate_le_jump hG hj) b).trans
        (le_iterate_of_growth hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have lift_prime_power_digit : ∀ i ≤ 8, Lift (jump_1 (jump_1 G))^[99 ^ i] G' := fun i hi =>
    ⟨(h_loc_24614 i).1, fun b => ((h_loc_24614 i).2 b).trans
      ((iterate_le_jump hJ2 (by omega) b).trans (hTop b))⟩
  have h_loc_23311 : theta_locus_at 1 G^[99 ^ 1] G' :=
    ⟨prime_power_window_iterate_jump hG (by norm_num), fun b => (jump_mono hJ1 (iterate_le_jump hG (by norm_num)) b).trans
      ((le_jump_of_two_iterate_bounds hJ2 b).trans (hTop b))⟩
  have h_loc_18398 := alg_size_arithmetic _ _ (h_loc_9832 0)
  have h_loc_2075 := count _ _ (h_loc_9832 0)
  have h_loc_13788 := dependent _ _ (h_loc_9832 1) h_loc_18398 h_loc_2075
  have h_loc_21476 := alg_size_arithmetic _ _ (h_loc_9832 2)
  have h_loc_5743 := h_arg_13915 _ _ (h_loc_9832 2) h_loc_13788
  have h_loc_16606 : ∀ i, is_adapted_family (jump_1 (jump_1 G))^[99 ^ i] := fun i =>
    exists_bounded_rational_representation _ _ (h_le_5737 1 (by norm_num) i) h_loc_18398
  have h_loc_19440 := integral_extension_condition_iterate_jump _ _ (h_le_5737 3 (by norm_num) 5) h_loc_21476 h_loc_5743
  have h_loc_7187 := alg_size_arithmetic _ _ (h_loc_24614 0)
  have h_loc_17162 := alg_size_arithmetic _ _ (h_loc_24614 1)
  have h_loc_6192 := count _ _ (h_loc_24614 1)
  have h_loc_18326 := aeval_graph_eq_zero _ _ (h_loc_24614 1)
  have h_loc_22473 := cramer _ _ (h_loc_24614 1) h_loc_7187 (h_loc_16606 1)
  have h_loc_7089 := alg_size_arithmetic _ _ (h_loc_24614 2)
  have h_loc_7952 := count _ _ (h_loc_24614 2)
  have h_loc_11284 := aeval_graph_eq_zero _ _ (h_loc_24614 2)
  have h_loc_245 := dependent _ _ (h_loc_24614 2) h_loc_17162 h_loc_6192
  have h_loc_11773 := h_arg_332 _ _ (h_loc_24614 2) h_loc_18326
  have h_loc_17013 := cramer _ _ (h_loc_24614 2) h_loc_17162 (h_loc_16606 2)
  have h_loc_7438 := h_arg_14786 _ _ (h_loc_24614 2) h_loc_17162 h_loc_22473
  have h_loc_7860 := alg_size_arithmetic _ _ (h_loc_24614 3)
  have h_loc_7786 := count _ _ (h_loc_24614 3)
  have h_loc_15522 := dependent _ _ (h_loc_24614 3) h_loc_7089 h_loc_7952
  have h_loc_17344 := h_arg_332 _ _ (h_loc_24614 3) h_loc_11284
  have h_loc_8876 := cramer _ _ (h_loc_24614 3) h_loc_7089 (h_loc_16606 3)
  have h_loc_6036 := h_arg_14786 _ _ (h_loc_24614 3) h_loc_7089 h_loc_17013
  have h_loc_10664 := quot _ _ (h_loc_24614 3) (h_loc_16606 3) h_loc_245 h_loc_11773 h_loc_7438
  have h_loc_14962 := alg_size_arithmetic _ _ (h_loc_24614 4)
  have h_loc_23862 := count _ _ (h_loc_24614 4)
  have h_loc_9921 := simple _ _ (h_loc_24614 4)
  have h_loc_15580 := dependent _ _ (h_loc_24614 4) h_loc_7860 h_loc_7786
  have h_loc_5894 := h_arg_13915 _ _ (h_loc_24614 4) h_loc_15522
  have h_loc_2042 := h_arg_332 _ _ (h_loc_24614 4) (aeval_graph_eq_zero _ _ (h_loc_24614 3))
  have h_loc_1593 := cramer _ _ (h_loc_24614 4) h_loc_7860 (h_loc_16606 4)
  have h_loc_21934 := h_arg_14786 _ _ (h_loc_24614 4) h_loc_7860 h_loc_8876
  have h_loc_4159 := quot _ _ (h_loc_24614 4) (h_loc_16606 4) h_loc_15522 h_loc_17344 h_loc_6036
  have h_loc_2818 := h_arg_3424 _ _ (h_loc_24614 4) h_loc_7786
  have h_loc_18110 := span _ _ (h_loc_24614 4) h_loc_7860 (h_loc_16606 4) h_loc_15522 h_loc_8876 h_loc_6036 h_loc_10664
  have top := lift_prime_power_digit 5 (by norm_num)
  exact ⟨alg_size_arithmetic _ _ top, exists_bounded_rational_representation _ _ h_loc_23311 h_loc_18398, dependent _ _ top h_loc_14962 h_loc_23862,
    h_arg_13915 _ _ top h_loc_15580, quot _ _ top (h_loc_16606 5) h_loc_15580 h_loc_2042 h_loc_21934,
    span _ _ top h_loc_14962 (h_loc_16606 5) h_loc_15580 h_loc_1593 h_loc_21934 h_loc_4159, simple _ _ top,
    deriv _ _ top h_loc_14962 (h_loc_16606 5) h_loc_9921, norm _ _ top (h_loc_16606 5),
    etale _ _ top specialize_to_univariate_1 h_loc_2818,
    integral _ _ top exists_monic_relation_with_degree_bounds_1 (h_loc_16606 5) h_loc_5894 h_loc_18110 h_loc_19440,
    exists_relation_nonzero_mod_residue _ _ top (h_loc_16606 5) h_loc_5894⟩

end w_arith.V.EffectiveForm_1.Pol_100
