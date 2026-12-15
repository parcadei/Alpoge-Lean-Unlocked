module
public import P.IntegerPolynomialComplexity_M49683

@[expose] public section

namespace Corollaries_1

open PowerSeries

private def scaled_exponent (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma integer_bound_monotone (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    scaled_exponent N a ≤ scaled_exponent N b := by
  unfold scaled_exponent; split_ifs <;> omega

private lemma integer_bound_superadditive (N : ℕ) (a b : ℤ) :
    scaled_exponent N a + scaled_exponent N b ≤ scaled_exponent N (a + b) := by
  unfold scaled_exponent; split_ifs <;> omega

private def power_series_coefficient_condition (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, rational_polynomial_height_condition H (scaled_exponent N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def constant_bound_of_nat_abs_le (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section FiniteGenerationPrinciple

variable {H N M : ℕ} (hW : exists_integral_scaled_polynomial) (hH : 2 ≤ H)
include hW hH

private lemma power_series_coefficient_condition.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : power_series_coefficient_condition H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    power_series_coefficient_condition H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := integer_bound_monotone N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma power_series_coefficient_condition.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : power_series_coefficient_condition H N M d c A)
    (hB : power_series_coefficient_condition H N M d' c' B) :
    power_series_coefficient_condition H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_loc_20671, -⟩ := hW H hH
  intro k hk
  have := h_loc_20671 A B (fun i => scaled_exponent N ((i : ℤ) - d) + c)
    (fun j => scaled_exponent N ((j : ℤ) - d') + c')
    (fun k => scaled_exponent N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := integer_bound_superadditive N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma power_series_coefficient_condition.add {dA h_le_1636 isa_101 coordinate_transform : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : power_series_coefficient_condition H N M dA isa_101 A) (hB : power_series_coefficient_condition H N M h_le_1636 coordinate_transform B)
    (h_le_1245 : d ≤ dA) (h_loc_15222 : d ≤ h_le_1636) (h_loc_24499 : isa_101 ≤ c) (h_loc_13642 : coordinate_transform ≤ c) :
    power_series_coefficient_condition H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH h_le_1245 h_loc_24499
  have hB' := hB.mono hW hH h_loc_15222 h_loc_13642
  obtain ⟨-, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact log_height_add_le_of_finrank_le _ _ _ (hA' n hn) (hB' n hn)

private lemma power_series_coefficient_condition.fg_adjoin_and_is_transcendence_basis {dA h_le_1636 isa_101 coordinate_transform : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : power_series_coefficient_condition H N M dA isa_101 A) (hB : power_series_coefficient_condition H N M h_le_1636 coordinate_transform B)
    (h_le_1245 : d ≤ dA) (h_loc_15222 : d ≤ h_le_1636) (h_loc_24499 : isa_101 ≤ c) (h_loc_13642 : coordinate_transform ≤ c) :
    power_series_coefficient_condition H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH h_le_1245 h_loc_24499
  have hB' := hB.mono hW hH h_loc_15222 h_loc_13642
  obtain ⟨-, -, -, -, -, log_height_add_le_of_finrank_le, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact log_height_add_le_of_finrank_le _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma power_series_coefficient_condition.constant_bound_of_nat_abs_le {k : ℤ} (hk : k.natAbs ≤ H) :
    power_series_coefficient_condition H N M 0 1 (constant_bound_of_nat_abs_le k) := by
  obtain ⟨-, house_zero_2, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [Corollaries_1.constant_bound_of_nat_abs_le, coeff_C]
  split_ifs with h
  · subst h
    simpa [scaled_exponent] using hconst k hk
  · exact house_zero_2 _

private lemma power_series_coefficient_condition.X : power_series_coefficient_condition H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, house_zero_2, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [scaled_exponent] using hconst 1 (by omega)
  · exact house_zero_2 _

private lemma power_series_coefficient_condition.derivative_coeff_bound {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : power_series_coefficient_condition H N M d c A) (wed_100 : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (h_loc_1383 : N ≤ H) :
    power_series_coefficient_condition H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, house_zero_2, -, -, -, -, -, h_loc_18593, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [wed_100 _ h, zero_mul]
    exact house_zero_2 _
  · have hb := h_loc_18593 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end FiniteGenerationPrinciple

private lemma derivative_coeff_eventually_zero {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (wed_100 : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, wed_100 (n + 1) (by omega), zero_mul]

private lemma derivative_product_identity (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    shifted_power_series (j₀ : Polynomial ℚ) ψ =
      (constant_bound_of_nat_abs_le 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          constant_bound_of_nat_abs_le 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (constant_bound_of_nat_abs_le a + X)) * (X * (constant_bound_of_nat_abs_le a + X))) *
          ((ψ * (constant_bound_of_nat_abs_le a + ψ)) * (ψ * (constant_bound_of_nat_abs_le a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (constant_bound_of_nat_abs_le 1728 * constant_bound_of_nat_abs_le g + constant_bound_of_nat_abs_le b * ψ + ψ * ψ) *
          ((X * (constant_bound_of_nat_abs_le a + X)) * (X * (constant_bound_of_nat_abs_le a + X))) -
        derivative ψ * derivative ψ *
          (constant_bound_of_nat_abs_le 1728 * constant_bound_of_nat_abs_le g + constant_bound_of_nat_abs_le b * X + X * X) *
          ((ψ * (constant_bound_of_nat_abs_le a + ψ)) * (ψ * (constant_bound_of_nat_abs_le a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [shifted_power_series, constant_bound_of_nat_abs_le] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem integer_polynomial_criterion : integer_polynomial_condition_2 := by
  intro hW H N j₀ φ hj hN hH h_loc_1383 h0 h1 hk
  have hle_122 : 2 ≤ H := by omega
  obtain ⟨hmono, house_zero_2, h_le_6741, -⟩ := hW H hle_122
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with h_loc_18013
  have wed_100 : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [h_loc_18013, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : power_series_coefficient_condition H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [h_loc_18013, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact house_zero_2 _
      · rw [h1]
        simpa [scaled_exponent] using h_le_6741
      · have := hk n h2 hnN
        convert this using 2
        unfold scaled_exponent
        split_ifs <;> omega
    · exact house_zero_2 _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have h_mem_2291 : N ≤ H := by omega
  have h_prime_12 := hψ.derivative_coeff_bound hW hle_122 wed_100 hNM h_mem_2291
  have hv1 := derivative_coeff_eventually_zero wed_100
  have h_loc_17252 := h_prime_12.derivative_coeff_bound hW hle_122 hv1 hNM h_mem_2291
  have h_loc_16653 := h_loc_17252.derivative_coeff_bound hW hle_122 (derivative_coeff_eventually_zero hv1) hNM h_mem_2291
  obtain ⟨a, b, g, h_arg_2364⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases h_arg_2364 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases h_arg_2364 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases h_arg_2364 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : power_series_coefficient_condition H N (N + 1) 1 1 X := power_series_coefficient_condition.X hW hle_122
  have hA : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le a) := power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 ha
  have hB : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le b) := power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 hb
  have hG : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le g) := power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 hg
  have h1728 : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le 1728) :=
    power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 (by norm_num; omega)
  have h2 : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le 2) :=
    power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 (by norm_num; omega)
  have h3 : power_series_coefficient_condition H N (N + 1) 0 1 (constant_bound_of_nat_abs_le 3) :=
    power_series_coefficient_condition.constant_bound_of_nat_abs_le hW hle_122 (by norm_num; omega)
  have hD := power_series_coefficient_condition.fg_adjoin_and_is_transcendence_basis hW hle_122 (-2) 7
    (h2.mul hW hle_122 hM (h_prime_12.mul hW hle_122 hM h_loc_16653))
    (h3.mul hW hle_122 hM (h_loc_17252.mul hW hle_122 hM h_loc_17252)) (by omega) (by omega) (by omega) (by omega)
  have h_loc_19477 := hXs.mul hW hle_122 hM
    (power_series_coefficient_condition.add hW hle_122 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have h_loc_19448 := hψ.mul hW hle_122 hM
    (power_series_coefficient_condition.add hW hle_122 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have h_loc_20759 := h_loc_19477.mul hW hle_122 hM h_loc_19477
  have h_loc_18812 := h_loc_19448.mul hW hle_122 hM h_loc_19448
  have pol_110 := (hD.mul hW hle_122 hM h_loc_20759).mul hW hle_122 hM h_loc_18812
  have hco_100 := h1728.mul hW hle_122 hM hG
  have h_ne_zero_775 := power_series_coefficient_condition.add hW hle_122 0 4
    (power_series_coefficient_condition.add hW hle_122 0 3 hco_100 (hB.mul hW hle_122 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW hle_122 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := power_series_coefficient_condition.add hW hle_122 0 4
    (power_series_coefficient_condition.add hW hle_122 0 3 hco_100 (hB.mul hW hle_122 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW hle_122 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have h_loc_5274 := h_prime_12.mul hW hle_122 hM h_prime_12
  have polynomial_relation_iff := ((h_loc_5274.mul hW hle_122 hM h_loc_5274).mul hW hle_122 hM h_ne_zero_775).mul hW hle_122 hM h_loc_20759
  have combined_bound_eq := (h_loc_5274.mul hW hle_122 hM hQx).mul hW hle_122 hM h_loc_18812
  have szp_100 := power_series_coefficient_condition.fg_adjoin_and_is_transcendence_basis hW hle_122 2 27
    (power_series_coefficient_condition.add hW hle_122 2 26 pol_110 polynomial_relation_iff (by omega) (by omega) (by omega) (by omega))
    combined_bound_eq (by omega) (by omega) (by omega) (by omega)
  rw [derivative_product_identity j₀ a b g h_arg_2364 ψ]
  refine hmono _ _ _ ?_ (szp_100 (N + 1) le_rfl)
  unfold scaled_exponent
  split_ifs <;> omega

end Corollaries_1
