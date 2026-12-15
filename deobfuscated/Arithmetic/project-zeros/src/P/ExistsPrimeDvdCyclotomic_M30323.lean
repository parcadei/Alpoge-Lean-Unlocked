import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma linear_lt_pow (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    have h5 : N ^ 5 = N ^ 4 * N := pow_succ N 4
    rw [h5]
    norm_num at h4
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : N ^ i * 2 ≤ N ^ i * N := Nat.mul_le_mul_left _ hN
    have h2 : N + 1 ≤ i * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

open Polynomial in
private lemma cyclotomic_eval_lower_bound (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have h_loc_8813 : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval h_loc_8813 n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma cyclotomic_prime_divisor_bound (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (h_mem_811 : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, h_monic_31, global_bound_of_local_estimates_1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at global_bound_of_local_estimates_1
    exact hk global_bound_of_local_estimates_1
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have scaled_root_bound : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← global_bound_of_local_estimates_1, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp scaled_root_bound
  have eva_108 : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have h_loc_17958 : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one eva_108
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at global_bound_of_local_estimates_1
    exact h_monic_31 (global_bound_of_local_estimates_1 ▸ h_mem_811)
  have height_ratio_le : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [global_bound_of_local_estimates_1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR h_loc_23653 => ?_, ?_⟩
  · by_cases matrix_submodule_condition_23 : R = Q
    · exact matrix_submodule_condition_23.le
    · rw [global_bound_of_local_estimates_1] at h_loc_23653
      rcases (Nat.Prime.dvd_mul hR).mp h_loc_23653 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) matrix_submodule_condition_23
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) h_loc_17958)
        omega
  · have ten_101 : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [height_ratio_le, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [ten_101, sub_self]

open Polynomial in
private lemma prime_sq_not_dvd_cyclotomic_eval (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (h_arg_5403 : Odd Q) (h_mem_811 : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (h_loc_13451 : ℕ)
    (hΦ : (h_loc_13451 : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ h_loc_13451 := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel h_mem_811
  have has_matrix_derivative_at_ratio : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h_mem_811) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have exists_mvpolynomial_of_bivariate := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at exists_mvpolynomial_of_bivariate
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow has_matrix_derivative_at_ratio.ne' (by omega)
  have log_height_nat_cast_le_finrank_mul : (x - 1) * h_loc_13451 ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at exists_mvpolynomial_of_bivariate
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at exists_mvpolynomial_of_bivariate
    exact exists_mvpolynomial_of_bivariate
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have h_le_8658 := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) h_arg_5403 hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at h_le_8658
  intro hsq
  have wed_100 := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul wed_100 hsq).trans log_height_nat_cast_le_finrank_mul
  have eva_108 : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le eva_108, h_le_8658] at h3
  omega

theorem exists_prime_dvd_cyclotomic {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (h_arg_6733 : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have h_loc_24529 : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with h_arg_2180
  have h_loc_15129 : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have h_loc_19003 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hei_109 := cyclotomic_eval_lower_bound (N : ℝ) n j h_loc_19003 hj h_loc_24529
  rw [h_loc_15129] at hei_109
  have hb := linear_lt_pow N j hN (by omega)
  have h_mem_1178 : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
    have : ((j * (N + 1) + 1 : ℕ) : ℝ) < ((N ^ j : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  obtain ⟨s, hs⟩ : ∃ s, n.totient = s + 1 := ⟨n.totient - 1, by omega⟩
  have hc : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hca : (N : ℝ) + 1 ≤ (N : ℝ) ^ j - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.one_lt.le
    nlinarith
  have hlo_102 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left h_mem_1178 h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_loc_14817 : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le hlo_102 hei_109
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have h_mem_1097 : (j : ℤ) < Φ := by exact_mod_cast h_loc_14817
  have h_le_998 : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set h_loc_13451 : ℕ := Φ.toNat with h_arg_10575
  have h_loc_22581 : (h_loc_13451 : ℤ) = Φ := Int.toNat_of_nonneg h_le_998
  have h_lt_192 : j < h_loc_13451 := by have := h_mem_1097; rw [← h_loc_22581] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have szp_100 : ∀ Q : ℕ, Q.Prime → Q ∣ h_loc_13451 → Q = j := by
    intro Q hQ h_loc_7783
    have h_loc_24022 : (Q : ℤ) ∣ Φ := by rw [← h_loc_22581]; exact_mod_cast h_loc_7783
    have h_mem_811 := hcon Q hQ h_loc_24022
    have hmax := (cyclotomic_prime_divisor_bound N (n * j) Q (by omega) hk hQ h_mem_811 h_loc_24022).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp h_mem_811 with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have h_ne_15 : h_loc_13451 ≠ 1 := by omega
  have h_loc_2026 : j ∣ h_loc_13451 := by
    have := szp_100 _ (Nat.minFac_prime h_ne_15) (Nat.minFac_dvd h_loc_13451)
    rw [← this]
    exact Nat.minFac_dvd h_loc_13451
  have h_loc_5454 : (j : ℤ) ∣ Φ := by rw [← h_loc_22581]; exact_mod_cast h_loc_2026
  have hsub := (cyclotomic_prime_divisor_bound N (n * j) j (by omega) hk hj (dvd_mul_left j n) h_loc_5454).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have h_loc_16538 := prime_sq_not_dvd_cyclotomic_eval N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub h_loc_13451 h_loc_22581
  have ten_101 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : h_loc_13451 ≠ 0)
    (fun {d} hd h => szp_100 d hd h)
  set L := h_loc_13451.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact h_loc_16538 (ten_101 ▸ pow_dvd_pow j hL)
  · have : h_loc_13451 ≤ j ^ 1 := by
      rw [ten_101]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end two_operator_vanishing_principle

end Deduction_1
