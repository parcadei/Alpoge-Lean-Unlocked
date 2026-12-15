module
public import P.PolynomialBoundSpec_M16620
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial AbcStatement_1

def polynomial_support_bound_condition (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ integer_ideal_condition (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def uniform_support_bound (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma integer_ideal_mul {x y : ℤ} (hx : integer_ideal_condition x) (hy : integer_ideal_condition y) : integer_ideal_condition (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma one_le_natural_radical (m : ℕ) : 1 ≤ naturalRadical_1 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma radical_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma radical_mul_le_1 (m n : ℕ) : naturalRadical_1 (m * n) ≤ naturalRadical_1 m * naturalRadical_1 n := by
  have hm1 := one_le_natural_radical m
  have hn1 := one_le_natural_radical n
  have h0 : naturalRadical_1 0 = 1 := by simp [naturalRadical_1]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma radical_sq_le_of_small_simple_primes {x : ℤ} (hx0 : x ≠ 0) (hx : integer_ideal_condition x) : naturalRadical_1 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical_1
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma sextic_homogenization_eval (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (differential_exactness f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, differential_exactness]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def integral_polynomial : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma quintic_nat_degree : integral_polynomial.natDegree = 5 := by
  rw [integral_polynomial, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma rising_quintic_separable : (integral_polynomial.map (Int.castRingHom ℚ)).Separable := by
  have h : integral_polynomial.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [integral_polynomial, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma eval_rising_quintic (x : ℚ) :
    (integral_polynomial.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [integral_polynomial, Finset.prod_range_succ]

private lemma progression_product_five (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    differential_exactness integral_polynomial a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := sextic_homogenization_eval integral_polynomial a hr
  rw [quintic_nat_degree, eval_rising_quintic] at h
  have h' : (differential_exactness integral_polynomial a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma rising_quintic_expansion : integral_polynomial =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [integral_polynomial, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma rising_quintic_coeff_bound (i : ℕ) : |integral_polynomial.coeff i| ≤ (50 : ℕ) := by
  rw [rising_quintic_expansion]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma height_bound_of_radical_le {K : ℝ}
    (h_loc_5254 : ∀ a b : ℤ, IsCoprime a b → b * differential_exactness integral_polynomial a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((integral_polynomial.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (naturalRadical_1 (b * differential_exactness integral_polynomial a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (co_mul_vec_eq_map_of_real_mul_vec : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ integer_ideal_condition (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ integer_ideal_condition a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ integer_ideal_condition (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ integer_ideal_condition (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, projection_eq_of_bracket_eq_zero⟩ : a + 3 * r ≠ 0 ∧ integer_ideal_condition (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, transpose_mul_form_eq_form_mul⟩ : a + 4 * r ≠ 0 ∧ integer_ideal_condition (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have first_period_eq : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : integer_ideal_condition M :=
    integer_ideal_mul (integer_ideal_mul (integer_ideal_mul (integer_ideal_mul p0 p1) p2) projection_eq_of_bracket_eq_zero) transpose_mul_form_eq_form_mul
  have eva_108 : r * differential_exactness integral_polynomial a r ≠ 0 := by
    rw [progression_product_five a hr]
    exact mul_ne_zero hr first_period_eq
  have hei_109 := h_loc_5254 a r co_mul_vec_eq_map_of_real_mul_vec eva_108
  rw [progression_product_five a hr, quintic_nat_degree] at hei_109
  have h_loc_9777 : naturalRadical_1 (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc naturalRadical_1 (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * naturalRadical_1 M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((radical_mul_le_1 _ _).trans
            (Nat.mul_le_mul_right _ (radical_le_self (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * naturalRadical_1 M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (radical_sq_le_of_small_simple_primes first_period_eq hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (naturalRadical_1 (r * M).natAbs : ℝ) with h_loc_18331
  have h_loc_25084 : |(r : ℝ)| ≤ H := le_max_right _ _
  have h_mem_2390 : |(a : ℝ)| ≤ H := le_max_left _ _
  have hle_101 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have h_ne_zero_173 : 0 < H := by linarith
  have h_loc_5629 : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k matrix_comparison_of_local_data h_le_8537
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg matrix_comparison_of_local_data]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have h_le_5751 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact h_loc_5629 _ (by norm_num) (by norm_num)
  have h_le_389 : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [h_loc_18331]; exact_mod_cast h_loc_9777
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hei_109
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_ne_zero_173.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add h_ne_zero_173]
    norm_num
  have hlo_118 : 0 ≤ R := Nat.cast_nonneg _
  have h_lt_1020 : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE hei_109 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left h_le_389 (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left h_lt_1020 (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt h_ne_zero_173.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem finsupp_polynomial_bound_of_integral_bound {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) :
    polynomial_support_bound_condition (uniform_support_bound K) := by
  intro a r hr co_mul_vec_eq_map_of_real_mul_vec hk
  have hB := height_bound_of_radical_le (K := (K integral_polynomial.natDegree 50 3 : ℝ))
    (fun a b hab eva_108 => h integral_polynomial rising_quintic_separable 50 3 rising_quintic_coeff_bound a b hab eva_108)
    hr co_mul_vec_eq_map_of_real_mul_vec hk
  rw [quintic_nat_degree] at hB
  have hC : ((uniform_support_bound K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [uniform_support_bound]
    norm_num
  have ha : (|a| : ℝ) ≤ ((uniform_support_bound K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((uniform_support_bound K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem dedekind_condition_of_support_bound {B : ℕ} (h : polynomial_support_bound_condition B) : finite_coprime_five_term_progressions := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, co_mul_vec_eq_map_of_real_mul_vec, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr co_mul_vec_eq_map_of_real_mul_vec hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end Corollaries_1
