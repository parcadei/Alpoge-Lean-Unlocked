module
public import P.SmoothHomogeneousFamilyBound_M39302

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat TensorProduct

private lemma pow_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma linear_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (pow_le_prime_power_window hG (x := x) (k := 2) (by omega))

private lemma quadratic_and_cubic_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := pow_le_prime_power_window hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma factorial_le_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem arithmetic_parameter_bound {G G' : ℕ → ℕ} (h_le_5658 : Lift G G') {g s N reduction_of_canonical_height_hypotheses rank degree_growth_parameter_bound N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (h_loc_9509 : reduction_of_canonical_height_hypotheses ∣ (G s)!) (hrank : rank ≤ G s) (complex_function_pairing : degree_growth_parameter_bound ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (degree_growth_parameter_bound + 2 + (g - 1)) ≤ G' s ∧
      max (max (homogeneous_family_growth_bound G s N reduction_of_canonical_height_hypotheses) (max N₀ N)) ((g + rank) * (degree_growth_parameter_bound + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, h_loc_21002⟩ := h_le_5658
  have hle : ∀ x, x ≤ G x := fun x => by have := linear_le_prime_power_window hG x; omega
  have exists_strip_exp_power : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have h_loc_9582 : G^[8] s ≤ G' s := (exists_strip_exp_power (by norm_num)).trans (h_loc_21002 s)
  have wed_100 : 2 * G s + 2 ≤ G^[2] s := linear_le_prime_power_window hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (degree_growth_parameter_bound + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (degree_growth_parameter_bound + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (quadratic_and_cubic_le_prime_power_window hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := exists_strip_exp_power (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have h_le_6503 : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have h_le_5812 : reduction_of_canonical_height_hypotheses ≤ (G s)! := Nat.le_of_dvd hfac h_loc_9509
  have h_le_1119 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have h_le_4236 : N₀ ≤ N := Nat.le_of_dvd h_le_1119 hN₀
  have period_pairing_add_left_1 : (G s)! ≤ G^[7] s := (factorial_le_prime_power_window_2 hG (G s)).trans (exists_strip_exp_power (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (quadratic_and_cubic_le_prime_power_window hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (linear_le_prime_power_window hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (factorial_le_prime_power_window_2 hG _).trans (hG.1 hc)
  have h_loc_10644 : homogeneous_family_growth_bound G s N reduction_of_canonical_height_hypotheses ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (quadratic_and_cubic_le_prime_power_window hG (G^[7] s)).2
    calc homogeneous_family_growth_bound G s N reduction_of_canonical_height_hypotheses ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold homogeneous_family_growth_bound
          exact Nat.mul_le_mul (Nat.mul_le_mul (h_le_6503.trans period_pairing_add_left_1) (h_le_5812.trans period_pairing_add_left_1)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have h_le_6494 : (G s)! ≤ G^[8] s := period_pairing_add_left_1.trans (exists_strip_exp_power (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans h_loc_9582, ?_⟩
  exact (max_le (max_le h_loc_10644 (max_le (h_le_4236.trans (h_le_6503.trans h_le_6494)) (h_le_6503.trans h_le_6494))) hWs).trans h_loc_9582

end w_arith.AbelianHeights_1.PolynomialRelations_11
