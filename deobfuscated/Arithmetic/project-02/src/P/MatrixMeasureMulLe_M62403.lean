import P.ResidueBasisLifts_M39371
import P.Place_M37035

namespace w_arith.PolynomialLinearAlgebra_1.Cone.NatArithmetic
open w_arith.V.EffectiveForm_1

private theorem lt_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_prime_power_window_2 hG _).le

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (le_iterate_of_growth hG k b'))

private theorem le_iterate_of_le_of_le {G : ℕ → ℕ} (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (maj_100 hG hij le_rfl)

private theorem pow_le_succ_iterate_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem pow_le_span_bounded_monomials {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := pow_le_succ_iterate_of_prime_power_window hG (by omega) (by omega)

private theorem mat_101 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (pow_le_succ_iterate_of_prime_power_window hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem lev_100 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (pow_le_succ_iterate_of_prime_power_window hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem factorial_mul_exp_pow_le {G : ℕ → ℕ} (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (pow_le_span_bounded_monomials hG hx hx)

private theorem apply_le_iterate_succ {G : ℕ → ℕ} (hG : Num_100 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem add_five_le_window {G : ℕ → ℕ} (hG : Num_100 G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem exists_positive_weight_bound {G : ℕ → ℕ} (hG : Num_100 G) {Q : System} {s n i : ℕ} (hQ : Q.Pol_100 s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.hom_congruence_of_trace_nondegenerate s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨log_height_le_of_size_bound, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have h_mem_1729 : Q.N ≤ s := by omega
  have h_mem_2178 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have h_lt_972 : 0 < Q.hom_congruence_of_trace_nondegenerate s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.hom_congruence_of_trace_nondegenerate s with hlv
  have polynomial_bound_of_joint_filtration : s + 5 ≤ G^[1] s := add_five_le_window hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans polynomial_bound_of_joint_filtration
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := pow_le_span_bounded_monomials hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := mat_101 hG hA1 (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num))
  have complex_derivative_eq : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := factorial_mul_exp_pow_le hG hA2
  have hL : lv ≤ G^[5] s := mat_101 hG (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num)) complex_derivative_eq
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := mat_101 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := lev_100 hG hK1 (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num))
  have blo_104 : s * K ≤ G^[4] s := mat_101 hG (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num)) hK2
  have h_loc_11438 : s * K * lv ≤ G^[6] s := mat_101 hG (le_iterate_of_le_of_le hG blo_104 (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := lev_100 hG h_loc_11438 (le_iterate_of_le_of_le hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    mat_101 hG hM1 (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num))
  have norm_inv_two_mul_i_le_one : i ≤ G^[6] s := le_iterate_of_le_of_le hG (hi.trans (mat_101 hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    mat_101 hG (lev_100 hG h_loc_11438 norm_inv_two_mul_i_le_one) (le_iterate_of_le_of_le hG (l1 _ (by omega)) (by norm_num))
  have h_le_3666 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    lev_100 hG (le_iterate_of_le_of_le hG (lev_100 hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, le_iterate_of_le_of_le hG hM (by norm_num), apply_le_iterate_succ hG h_le_3666, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h_lt_972
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ h_lt_972
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L polynomial_matrix_data_4
    have h_loc_24179 := le_iterate_of_le_of_le hG hM (show 8 ≤ 11 by norm_num)
    have h_loc_16572 := le_iterate_of_le_of_le hG he (show 8 ≤ 11 by norm_num)
    have := lev_100 hG (lev_100 hG (mat_101 hG h_loc_24179 polynomial_matrix_data_4) (mat_101 hG h_loc_16572 polynomial_matrix_data_4)) (le_iterate_of_le_of_le hG polynomial_matrix_data_4 (show 11 ≤ 13 by norm_num))
    exact this

end w_arith.PolynomialLinearAlgebra_1.Cone.NatArithmetic
