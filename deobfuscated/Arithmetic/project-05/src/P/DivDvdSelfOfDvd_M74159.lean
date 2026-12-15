module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

private theorem gcd_dvd_product_of_primitive_relation {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have wed_100 : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu wed_100
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have h_loc_11960 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [h_loc_11960]
  exact dvd_add (dvd_add (hu.mul_right _) (wed_100.mul_right _)) (hw.mul_right _)

private theorem integer_prime_index_mul_le (h : prime_polynomial_condition_2) (x y : ℤ) :
    integer_prime_index (x * y) ≤ integer_prime_index x * integer_prime_index y := by
  unfold integer_prime_index
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem div_dvd_self_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem prime_index_le_rpow (h_loc_12449 : prime_polynomial_condition_1) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : compatible_with_subfield k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (integer_prime_index x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have ten_101 : ((integer_prime_index x : ℝ)) ^ k ≤ M := by
    calc (integer_prime_index x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast h_loc_12449 k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (integer_prime_index x : ℝ) = ((integer_prime_index x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem real_polynomial_estimate_1 : prime_asymptotic_condition := by
  intro h_loc_1568 h_loc_12449 ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu wed_100 hw heq
  have szp_100 := h0
  simp only [mul_ne_zero_iff] at szp_100
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, height_cons_one_le_sum⟩, hw0⟩ := szp_100
  have h_loc_11960 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB height_cons_one_le_sum) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with h_arg_5284
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [h_arg_5284, abs_neg]
  rw [hmax] at key
  have h_loc_9476 : (g : ℤ) ∣ A * B * C := gcd_dvd_product_of_primitive_relation hgcd heq
  have h_le_6348 : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr h_loc_11960) (Int.natAbs_dvd_natAbs.mpr h_loc_9476)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs h_loc_11960
    simp only [hX]
    exact_mod_cast h
  have h_mem_1160 : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have h_loc_5876 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_mem_1975 : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have first_period_eq : 0 < M := lt_of_lt_of_le (by simpa using hu0) h_mem_1160
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have mem_bot_of_is_algebraic : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have h_loc_5131 : integer_prime_index (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * integer_prime_index u * integer_prime_index v * integer_prime_index w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (div_dvd_self_of_dvd hga) (div_dvd_self_of_dvd hgb)) (div_dvd_self_of_dvd mem_bot_of_is_algebraic)
    calc _ ≤ integer_prime_index (A * B * C * u * v * w) :=
          h_loc_1568.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ integer_prime_index (A * B * C) * integer_prime_index u * integer_prime_index v * integer_prime_index w :=
          (integer_prime_index_mul_le h_loc_1568 _ _).trans (Nat.mul_le_mul_right _ ((integer_prime_index_mul_le h_loc_1568 _ _).trans
            (Nat.mul_le_mul_right _ (integer_prime_index_mul_le h_loc_1568 _ _))))
      _ ≤ (A * B * C).natAbs * integer_prime_index u * integer_prime_index v * integer_prime_index w := by
          gcongr
          exact h_loc_1568.2.2.1 _ (Int.natAbs_pos.mpr h_loc_11960)
  set R : ℝ := (integer_prime_index (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with h_loc_18331
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * integer_prime_index u * integer_prime_index v * integer_prime_index w := by
          rw [h_loc_18331]
          exact_mod_cast h_loc_5131
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact prime_index_le_rpow h_loc_12449 hp hu h_mem_1160
          · exact prime_index_le_rpow h_loc_12449 hq wed_100 h_loc_5876
          · exact prime_index_le_rpow h_loc_12449 hr hw h_mem_1975
      _ = X * M ^ S := by rw [hS, Real.rpow_add first_period_eq, Real.rpow_add first_period_eq]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have h_le_4187 : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul first_period_eq.le]
  have h_le_5587 : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub first_period_eq, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos first_period_eq _)]
  exact h_le_5587

end Corollaries_1
