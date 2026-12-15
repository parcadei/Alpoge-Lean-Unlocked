module

public import P.SizeRoot_M66928
import P.ExpNatLeThreePow_M02082

@[expose] public section

namespace Corollaries_1

private lemma exp_nat_le_three_pow_1 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma exp_twenty_five_squared_le : Real.exp 25 * Real.exp 25 ≤ 6 * 10 ^ 21 := by
  rw [← Real.exp_add, show (25 : ℝ) + 25 = ((50 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  calc Real.exp 1 ^ 50 ≤ (2.7182818286 : ℝ) ^ 50 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 50
    _ ≤ 6 * 10 ^ 21 := by norm_num

private lemma large_power_sum_le (N : ℕ) (hN : 1 ≤ N) :
    30612 + 3 ^ 25 * (3 * 10 ^ 28 * N ^ 2) ^ (1400 * N) ≤ (10 ^ 20 * N ^ 2) ^ (2000 * N) := by
  have hY : 10 ^ 100 * (3 * 10 ^ 28 * N ^ 2) ^ (2 * 700) ≤
      (10 ^ 20 * N ^ 2) ^ 2000 := by
    have h3 : 3 ^ (2 * 700) ≤ 10 ^ 700 :=
      (pow_mul 3 2 700).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) 700)
    have hlo_156 : 10 ^ 100 * 10 ^ 700 * (10 ^ 28) ^ (2 * 700) = (10 ^ 20) ^ 2000 := by
      simp only [← pow_mul, ← pow_add, Nat.reduceAdd, Nat.reduceMul]
    have hN2 : (N ^ 2) ^ (2 * 700) ≤ (N ^ 2) ^ 2000 :=
      pow_le_pow_right₀ (one_le_pow₀ hN) (by norm_num)
    rw [mul_pow, mul_pow, mul_pow, ← hlo_156]
    generalize 3 ^ (2 * 700) = P at h3 ⊢
    generalize 10 ^ 700 = K at h3 ⊢
    generalize (10 ^ 28) ^ (2 * 700) = A
    generalize 10 ^ 100 = M
    generalize (N ^ 2) ^ (2 * 700) = S at hN2 ⊢
    generalize (N ^ 2) ^ 2000 = T at hN2 ⊢
    calc M * (P * A * S) ≤ M * (K * A * T) := by gcongr
      _ = M * K * A * T := by ring
  have h_le_6454 : 1 ≤ (3 * 10 ^ 28 * N ^ 2) ^ (2 * 700) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_loc_18083 : 10 ^ 100 ≤ (10 ^ 100) ^ N :=
    calc 10 ^ 100 = (10 ^ 100) ^ 1 := (pow_one _).symm
      _ ≤ (10 ^ 100) ^ N := Nat.pow_le_pow_right (by positivity) hN
  rw [show 1400 * N = 2 * 700 * N by ring, pow_mul _ (2 * 700) N, pow_mul _ 2000 N]
  generalize (3 * 10 ^ 28 * N ^ 2) ^ (2 * 700) = Y at hY h_le_6454 ⊢
  generalize (10 ^ 20 * N ^ 2) ^ 2000 = Z at hY ⊢
  have h_loc_5409 : 1 ≤ Y ^ N := Nat.one_le_pow _ _ (by omega)
  calc 30612 + 3 ^ 25 * Y ^ N ≤ 10 ^ 100 * Y ^ N := by nlinarith
    _ ≤ (10 ^ 100) ^ N * Y ^ N := Nat.mul_le_mul_right _ h_loc_18083
    _ = (10 ^ 100 * Y) ^ N := (mul_pow _ _ _).symm
    _ ≤ Z ^ N := Nat.pow_le_pow_left hY N

private lemma geometric_ratio_le_linear (N : ℝ) (hN : 1 ≤ N) :
    (1 - 1 / (350 * N) / (4 - 1 / (350 * N))) / (1 - (1 - 1 / (350 * N) / (4 - 1 / (350 * N)))) ≤
      1400 * N := by
  have hη : 0 < 1 / (350 * N) := by positivity
  have h_le_3447 : 1 / (350 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = 4 / η - 2 := by
    intro η h0 h1
    have : 4 - η ≠ 0 := by linarith
    rw [sub_sub_cancel]
    field_simp
    ring
  rw [hk _ hη h_le_3447, one_div, div_inv_eq_mul]
  linarith

private lemma inverse_radius_le_quadratic (N : ℝ) (hN : 1 ≤ N) :
    (1 / (7 * N) * (1 / (350 * N)) / (16 * (Real.exp 25 * Real.exp 25) * 100))⁻¹ ≤
      3 * 10 ^ 28 * N ^ 2 := by
  have lie_103 : 0 < N := by linarith
  have heq : (1 / (7 * N) * (1 / (350 * N)) / (16 * (Real.exp 25 * Real.exp 25) * 100))⁻¹ =
      3920000 * (Real.exp 25 * Real.exp 25) * N ^ 2 := by
    field_simp
    ring
  rw [heq]
  have := exp_twenty_five_squared_le
  have hN2 : 0 ≤ N ^ 2 := by positivity
  nlinarith

private lemma cast_weierstrass_bound_eq_factorial_mul (r n X : ℕ)
    (hX : X = (10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1))) :
    (factorial_exponential_size_budget r n : ℝ) = r.factorial * (1000 * ((n : ℝ) + 1)) ^ r * 3 ^ X := by
  unfold factorial_exponential_size_budget
  rw [← hX]
  push_cast
  ring

theorem complex_exp_derivative_estimate : entire_derivative_bound_at_one := by
  intro r n G m hm hG hz h4 hA
  set N : ℝ := (n : ℝ) + 1 with h_loc_22791
  have hN : 1 ≤ N := by rw [h_loc_22791]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have lie_103 : 0 < N := by linarith
  have hη : 0 < 1 / (350 * N) := by positivity
  have h_le_3447 : 1 / (350 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_le_1469 : 1 / (7 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsplit : 3 * 100 * (1 / (350 * N)) + 1 / (7 * N) ≤ 1 / N := by
    field_simp
    norm_num
  have h_loc_3705 : (1 : ℝ) ≤ 3 * 10 ^ 28 * N ^ 2 := by nlinarith
  have hR : ((1400 * (n + 1) : ℕ) : ℝ) = 1400 * N := by rw [h_loc_22791]; push_cast; ring
  have hdisc : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / (350 * N) →
      ‖G s‖ ≤ Real.exp (3 * (100 + 1 + 100 ^ 2) + 6 + 3 ^ 25 * (3 * 10 ^ 28 * N ^ 2) ^
        (((1400 * (n + 1) : ℕ) : ℝ))) * Real.exp (1 / N * m) := fun s hs =>
    analytic_parameter_estimate (by norm_num) hm hη h_le_3447 (by positivity) h_le_1469 hsplit
      h_loc_3705 (inverse_radius_le_quadratic N hN) (by rw [hR]; exact geometric_ratio_le_linear N hN) hG hz h4 hA hs
  have ten_101 : ((1 / (350 * N)) ^ r)⁻¹ = (350 * N) ^ r := by
    rw [one_div, inv_pow, inv_inv]
  have h_le_6444 : (350 * N) ^ r ≤ (1000 * N) ^ r :=
    pow_le_pow_left₀ (by linarith only [lie_103]) (by linarith only [lie_103]) r
  have hm' : m / N = 1 / N * m := by ring
  have eq_zero_of_rat_mul_integral : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  have h_loc_13922 : 0 ≤ Real.exp (1 / N * m) := (Real.exp_pos _).le
  have hp0 : (0 : ℝ) ≤ (1000 * N) ^ r := pow_nonneg (by linarith only [lie_103]) r
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = (10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)) := ⟨_, rfl⟩
  have hK : (3 * (100 + 1 + 100 ^ 2) + 6 + 3 ^ 25 * (3 * 10 ^ 28 * N ^ 2) ^
      (((1400 * (n + 1) : ℕ) : ℝ)) : ℝ) ≤ X := by
    rw [Real.rpow_natCast, hX, h_loc_22791]
    have hc : (30612 : ℝ) + 3 ^ 25 * (3 * 10 ^ 28 * ((n : ℝ) + 1) ^ 2) ^ (1400 * (n + 1)) ≤
        (((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)) : ℕ) : ℝ) := by
      exact_mod_cast large_power_sum_le (n + 1) (by omega)
    generalize (3 * 10 ^ 28 * ((n : ℝ) + 1) ^ 2) ^ (1400 * (n + 1)) = u at hc ⊢
    generalize (((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)) : ℕ) : ℝ) = v at hc ⊢
    norm_num at hc ⊢
    linarith
  have hconst := cast_weierstrass_bound_eq_factorial_mul r n X hX
  rw [← h_loc_22791] at hconst
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℝ, E = Real.exp (3 * (100 + 1 + 100 ^ 2) + 6 + 3 ^ 25 *
      (3 * 10 ^ 28 * N ^ 2) ^ (((1400 * (n + 1) : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hE : E ≤ 3 ^ X := by
    rw [h_loc_18443]
    exact (Real.exp_le_exp.mpr hK).trans (exp_nat_le_three_pow_1 X)
  have h_loc_1940 : 0 ≤ E := by
    rw [h_loc_18443]
    exact (Real.exp_pos _).le
  rw [← h_loc_18443] at hdisc
  clear hK h_loc_18443 hX
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 1) r hη
    hG.diffContOnCl (fun z hz => hdisc z (by rw [mem_sphere_iff_norm] at hz; exact hz.le))
  have hfac : (r.factorial : ℝ) * (E * Real.exp (1 / N * m)) / (1 / (350 * N)) ^ r =
      r.factorial * (350 * N) ^ r * E * Real.exp (1 / N * m) := by
    rw [div_eq_mul_inv, ten_101]
    ring
  rw [hfac] at hC
  rw [hconst, hm']
  exact hC.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h_le_6444 eq_zero_of_rat_mul_integral) hE h_loc_1940 (mul_nonneg eq_zero_of_rat_mul_integral hp0)) h_loc_13922)

end Corollaries_1
