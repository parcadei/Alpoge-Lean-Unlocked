module
public import P.FinitePlaceOrder_M44073

public section

namespace Corollaries_1

open AbcStatement_1 Real

private theorem factorization_natural_radical (m p : ℕ) :
    (naturalRadical_1 m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  unfold naturalRadical_1
  rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]]
  exact Finset.sum_ite_eq' _ _ _

private theorem natural_radical_ne_zero (m : ℕ) : naturalRadical_1 m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero

private theorem integer_pair_size_ne_zero (x k : ℤ) : integer_pair_size x k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).pos
    split_ifs <;> positivity

private theorem factorization_integer_pair_size_1 (x k : ℤ) {p : ℕ} (hp : p.Prime) :
    (integer_pair_size x k).factorization p =
      if p ∈ k.natAbs.primeFactors then (if (p : ℤ) ∣ x then 2 else 1) else 0 := by
  unfold integer_pair_size
  rw [Nat.factorization_prod fun q hq => by
      have := (Nat.prime_of_mem_primeFactors hq).pos
      split_ifs <;> positivity,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    have hq' := Nat.prime_of_mem_primeFactors hq
    change _ = if q = p then (if (q : ℤ) ∣ x then 2 else 1) else 0
    by_cases h2 : q = p
    · subst h2
      by_cases h1 : (q : ℤ) ∣ x <;> simp [h1, Nat.factorization_pow, hq'.factorization]
    · by_cases h1 : (q : ℤ) ∣ x <;>
        simp [h1, h2, Nat.factorization_pow, hq'.factorization]]
  exact Finset.sum_ite_eq' _ _ _

private theorem mem_prime_factors_nat_abs_iff {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∈ k.natAbs.primeFactors ↔ (p : ℤ) ∣ k := by
  rw [Nat.mem_primeFactors, Int.ofNat_dvd_left]
  exact ⟨fun h => h.2.1, fun h => ⟨hp, h, Int.natAbs_ne_zero.mpr hk⟩⟩

private theorem factorization_integer_pair_size (x : ℤ) {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpk : (p : ℤ) ∣ k) : (integer_pair_size x k).factorization p = if (p : ℤ) ∣ x then 2 else 1 := by
  rw [factorization_integer_pair_size_1 x k hp]
  simp [(mem_prime_factors_nat_abs_iff hk hp).2 hpk]

private theorem prime_pow_dvd_iff_le_factorization {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime)
    (n : ℕ) : (p : ℤ) ^ n ∣ x ↔ n ≤ x.natAbs.factorization p := by
  rw [← Nat.cast_pow, Int.ofNat_dvd_left]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)

private theorem prime_dvd_iff_factorization_positive {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ x ↔ 1 ≤ x.natAbs.factorization p := by
  simpa using prime_pow_dvd_iff_le_factorization hx hp 1

private theorem radical_dvd_pair_product {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hk : x ^ 3 - y ^ 2 ≠ 0)
    (h_loc_10644 : szpiro_pair_condition x y) {Q : ℤ} (hQ : Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2)) :
    Int.gcd (x ^ 3) (-y ^ 2) * naturalRadical_1 Q.natAbs ∣ x.natAbs * y.natAbs * integer_pair_size x (x ^ 3 - y ^ 2) := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hG : Int.gcd (x ^ 3) (-y ^ 2) = Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) := by
    simp [Int.gcd, Int.natAbs_pow]
  rw [hG]
  have hC := integer_pair_size_ne_zero x (x ^ 3 - y ^ 2)
  have hR := natural_radical_ne_zero Q.natAbs
  have hg : Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) ≠ 0 := Nat.gcd_ne_zero_left (pow_ne_zero 3 hX)
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hg hR)
    (mul_ne_zero (mul_ne_zero hX hY) hC)).mp fun p hp => ?_
  rw [Nat.factorization_mul hg hR, Nat.factorization_mul (mul_ne_zero hX hY) hC,
    Nat.factorization_mul hX hY,
    Nat.factorization_gcd (pow_ne_zero 3 hX) (pow_ne_zero 2 hY)]
  simp only [Finsupp.add_apply, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, factorization_natural_radical]
  have hxa := prime_dvd_iff_factorization_positive hx hp
  have hyb := prime_dvd_iff_factorization_positive hy hp
  have hab : ¬ (4 ≤ x.natAbs.factorization p ∧ 6 ≤ y.natAbs.factorization p) := fun h =>
    h_loc_10644 p hp ⟨(prime_pow_dvd_iff_le_factorization hx hp 4).2 h.1,
      (prime_pow_dvd_iff_le_factorization hy hp 6).2 h.2⟩
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases hpk : (p : ℤ) ∣ x ^ 3 - y ^ 2
  · have hc := factorization_integer_pair_size x hk hp hpk
    have h1 : 1 ≤ (integer_pair_size x (x ^ 3 - y ^ 2)).factorization p := by rw [hc]; split_ifs <;> omega
    have h2 : 1 ≤ x.natAbs.factorization p → (integer_pair_size x (x ^ 3 - y ^ 2)).factorization p = 2 :=
      fun h => by rw [hc]; simp [hxa.2 h]
    by_cases hm : p ∈ Q.natAbs.primeFactors <;> simp only [hm, ite_true, ite_false] <;> omega
  · have hnab : ¬ (1 ≤ x.natAbs.factorization p ∧ 1 ≤ y.natAbs.factorization p) := fun h =>
      hpk (dvd_sub (dvd_pow (hxa.2 h.1) (by norm_num)) (dvd_pow (hyb.2 h.2) (by norm_num)))
    have hm' : p ∈ Q.natAbs.primeFactors →
        1 ≤ x.natAbs.factorization p ∨ 1 ≤ y.natAbs.factorization p := fun h => by
      have hpQ : (p : ℤ) ∣ Q := Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors h)
      rcases hpr.dvd_or_dvd (hpQ.trans hQ) with h' | h'
      · rcases hpr.dvd_or_dvd h' with h'' | h''
        · exact Or.inl (hxa.1 (hpr.dvd_of_dvd_pow h''))
        · exact Or.inr (hyb.1 (hpr.dvd_of_dvd_pow h''))
      · exact absurd h' hpk
    by_cases hm : p ∈ Q.natAbs.primeFactors
    · have := hm' hm
      simp only [hm, ite_true]
      omega
    · simp only [hm, ite_false]
      omega

private theorem sq_dvd_pair_size_of_left_zero {y : ℤ} (hy : y ≠ 0) (h_loc_10644 : szpiro_pair_condition 0 y) :
    y.natAbs ^ 2 ∣ integer_pair_size 0 (0 ^ 3 - y ^ 2) ^ 5 := by
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hk : (0 : ℤ) ^ 3 - y ^ 2 ≠ 0 := by simpa using hy
  have hC := integer_pair_size_ne_zero 0 ((0 : ℤ) ^ 3 - y ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hY) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hb : y.natAbs.factorization p ≤ 5 := by
    by_contra h
    exact h_loc_10644 p hp ⟨dvd_zero _, (prime_pow_dvd_iff_le_factorization hy hp 6).2 (by omega)⟩
  by_cases hpy : (p : ℤ) ∣ y
  · have hpk : (p : ℤ) ∣ (0 : ℤ) ^ 3 - y ^ 2 := dvd_sub (dvd_zero _) (dvd_pow hpy (by norm_num))
    rw [factorization_integer_pair_size 0 hk hp hpk]
    simp only [dvd_zero, ite_true]
    omega
  · have := (prime_dvd_iff_factorization_positive hy hp).not.mp hpy
    omega

private theorem cube_dvd_pair_size_of_right_zero {x : ℤ} (hx : x ≠ 0) (h_loc_10644 : szpiro_pair_condition x 0) :
    x.natAbs ^ 3 ∣ integer_pair_size x (x ^ 3 - 0 ^ 2) ^ 5 := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hk : x ^ 3 - (0 : ℤ) ^ 2 ≠ 0 := by simpa using hx
  have hC := integer_pair_size_ne_zero x (x ^ 3 - (0 : ℤ) ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hX) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have ha : x.natAbs.factorization p ≤ 3 := by
    by_contra h
    exact h_loc_10644 p hp ⟨(prime_pow_dvd_iff_le_factorization hx hp 4).2 (by omega), dvd_zero _⟩
  by_cases hpx : (p : ℤ) ∣ x
  · have hpk : (p : ℤ) ∣ x ^ 3 - (0 : ℤ) ^ 2 := dvd_sub (dvd_pow hpx (by norm_num)) (dvd_zero _)
    rw [factorization_integer_pair_size x hk hp hpk]
    simp only [hpx, ite_true]
    omega
  · have := (prime_dvd_iff_factorization_positive hx hp).not.mp hpx
    omega

private theorem fractional_power_growth_bound {M Q K ε : ℝ} (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hε : 0 < ε) (h_le_8804 : ε < 1 / 5) (h : M ≤ Q ^ 5) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  calc M ^ ((1 - 5 * ε) / 6) ≤ (Q ^ (5 : ℝ)) ^ ((1 - 5 * ε) / 6) := by
        refine Real.rpow_le_rpow hM ?_ he
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h
    _ = Q ^ (5 * ((1 - 5 * ε) / 6)) := by rw [← Real.rpow_mul (by linarith)]
    _ ≤ Q ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    _ ≤ K * Q ^ (1 + ε) := le_mul_of_one_le_left (by positivity) hK

private theorem power_le_of_fifth_power_bound {M P Q K ε : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 < ε) (h_loc_14038 : P ^ 6 ≤ M ^ 5) (h : M ≤ K * (P * Q) ^ (1 + ε)) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have hP' : P ≤ M ^ ((5 : ℝ) / 6) := by
    have h1 : P = (P ^ 6) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]; norm_num
    have h2 : M ^ ((5 : ℝ) / 6) = (M ^ 5) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) h_loc_14038 (by norm_num)
  have hsplit : M = M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) := by
    rw [← Real.rpow_add hM, show (1 - 5 * ε) / 6 + 5 * (1 + ε) / 6 = 1 by ring, Real.rpow_one]
  have ten_101 : P ^ (1 + ε) ≤ M ^ (5 * (1 + ε) / 6) :=
    calc P ^ (1 + ε) ≤ (M ^ ((5 : ℝ) / 6)) ^ (1 + ε) := Real.rpow_le_rpow hP hP' (by linarith)
      _ = M ^ (5 * (1 + ε) / 6) := by rw [← Real.rpow_mul hM.le]; ring_nf
  have hB : 0 < M ^ (5 * (1 + ε) / 6) := Real.rpow_pos_of_pos hM _
  refine le_of_mul_le_mul_right ?_ hB
  calc M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) = M := hsplit.symm
    _ ≤ K * (P * Q) ^ (1 + ε) := h
    _ = K * (P ^ (1 + ε) * Q ^ (1 + ε)) := by rw [Real.mul_rpow hP hQ]
    _ ≤ K * (M ^ (5 * (1 + ε) / 6) * Q ^ (1 + ε)) := by gcongr
    _ = K * Q ^ (1 + ε) * M ^ (5 * (1 + ε) / 6) := by ring

theorem szpiro_conjecture_holds_1 : uniform_error_of_szpiro_bound := by
  intro ε K hε h_le_8804 hK habc x y eva_108 h_loc_10644
  have hk : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr eva_108
  have analytic_geometry := integer_pair_size_ne_zero x (x ^ 3 - y ^ 2)
  have h_loc_3705 : (1 : ℝ) ≤ integer_pair_size x (x ^ 3 - y ^ 2) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr analytic_geometry
  have first_period_eq : (0 : ℤ) < max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| :=
    lt_of_lt_of_le (abs_pos.mpr hk) (le_max_right _ _)
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by rintro rfl; exact eva_108 rfl
    refine fractional_power_growth_bound (by exact_mod_cast first_period_eq.le) h_loc_3705 hK hε h_le_8804 ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero analytic_geometry) 5) (sq_dvd_pair_size_of_left_zero hy h_loc_10644)
    have h_loc_19620 : max (max (|(0 : ℤ)| ^ 3) (y ^ 2)) |(0 : ℤ) ^ 3 - y ^ 2| =
        ((y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow, sq_abs, sq_nonneg]
    rw [h_loc_19620]
    exact_mod_cast hd
  by_cases hy : y = 0
  · subst hy
    refine fractional_power_growth_bound (by exact_mod_cast first_period_eq.le) h_loc_3705 hK hε h_le_8804 ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero analytic_geometry) 5) (cube_dvd_pair_size_of_right_zero hx h_loc_10644)
    have h_loc_19620 : max (max (|x| ^ 3) ((0 : ℤ) ^ 2)) |x ^ 3 - (0 : ℤ) ^ 2| =
        ((x.natAbs ^ 3 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow]
    rw [h_loc_19620]
    exact_mod_cast hd
  have h_loc_3967 := habc (x ^ 3) (-y ^ 2) (x ^ 3 - y ^ 2) (pow_ne_zero 3 hx)
    (neg_ne_zero.mpr (pow_ne_zero 2 hy)) hk (by ring)
  have hgx : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ x ^ 3 := Int.gcd_dvd_left ..
  have hgy : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ -y ^ 2 := Int.gcd_dvd_right ..
  have hg1 : 1 ≤ Int.gcd (x ^ 3) (-y ^ 2) := Int.gcd_pos_of_ne_zero_left _ (pow_ne_zero 3 hx)
  have hlo_102 : ∀ Q : ℤ, Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) →
      Int.gcd (x ^ 3) (-y ^ 2) * naturalRadical_1 Q.natAbs ∣
        x.natAbs * y.natAbs * integer_pair_size x (x ^ 3 - y ^ 2) :=
    fun Q hQ => radical_dvd_pair_product hx hy hk h_loc_10644 hQ
  generalize Int.gcd (x ^ 3) (-y ^ 2) = g at h_loc_3967 hgx hgy hg1 hlo_102
  have hgk : (g : ℤ) ∣ x ^ 3 - y ^ 2 := by
    have := dvd_add hgx hgy
    rwa [← sub_eq_add_neg] at this
  have hA := Int.ediv_mul_cancel hgx
  have hB := Int.ediv_mul_cancel hgy
  have hC := Int.ediv_mul_cancel hgk
  have h_loc_2748 : x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) * ((x ^ 3 - y ^ 2) / (g : ℤ)) ∣
      x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) := by
    refine ⟨-((g : ℤ) ^ 3), ?_⟩
    calc x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) =
        -((x ^ 3 / (g : ℤ) * g) * (-y ^ 2 / (g : ℤ) * g) * ((x ^ 3 - y ^ 2) / (g : ℤ) * g)) := by
          rw [hA, hB, hC]; ring
      _ = _ := by ring
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero
    (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)) analytic_geometry)) (hlo_102 _ h_loc_2748)
  simp only [abs_pow, abs_neg, sq_abs] at h_loc_3967
  have h_le_4943 : (x.natAbs : ℝ) ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  have h_le_5311 : (y.natAbs : ℝ) ^ 2 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (sq_abs y).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h_le_7479 : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    exact_mod_cast first_period_eq
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  refine power_le_of_fifth_power_bound (P := (x.natAbs : ℝ) * y.natAbs) h_le_7479
    (by positivity) (by positivity) (by linarith) hε ?_ ?_
  · calc ((x.natAbs : ℝ) * y.natAbs) ^ 6 = ((x.natAbs : ℝ) ^ 3) ^ 2 * ((y.natAbs : ℝ) ^ 2) ^ 3 := by
          ring
      _ ≤ M ^ 2 * M ^ 3 := by gcongr
      _ = M ^ 5 := by ring
  · have h_loc_6483 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    calc _ ≤ _ := h_loc_3967
      _ = K * ((g : ℝ) * (naturalRadical_1 (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by ring
      _ ≤ K * ((g : ℝ) ^ (1 + ε) *    (naturalRadical_1 (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by
        gcongr
        exact Real.self_le_rpow_of_one_le h_loc_6483 (by linarith)
      _ = K * ((g : ℝ) * (naturalRadical_1 (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ)) ^ (1 + ε) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ K * ((x.natAbs : ℝ) * y.natAbs * integer_pair_size x (x ^ 3 - y ^ 2)) ^ (1 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
          (by linarith)
        exact_mod_cast hle

end Corollaries_1
