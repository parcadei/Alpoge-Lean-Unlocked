module
public import P.IntegerPolynomialComplexity_M49683

@[expose] public section

namespace Corollaries_1

open Polynomial

private theorem complexity_eq_sum_of_support_subset_1 (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    integer_polynomial_complexity Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeff_nat_abs_le_complexity (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ integer_polynomial_complexity Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem integer_polynomial_complexity_add_le (P Q : ℤ[X]) :
    integer_polynomial_complexity (P + Q) ≤ integer_polynomial_complexity P + integer_polynomial_complexity Q := by
  classical
  rw [complexity_eq_sum_of_support_subset_1 (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    complexity_eq_sum_of_support_subset_1 P Finset.subset_union_left,
    complexity_eq_sum_of_support_subset_1 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem integer_polynomial_complexity_neg (P : ℤ[X]) : integer_polynomial_complexity (-P) = integer_polynomial_complexity P := by
  simp [integer_polynomial_complexity]

private theorem integer_polynomial_complexity_sum_le {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    integer_polynomial_complexity (∑ i ∈ s, f i) ≤ ∑ i ∈ s, integer_polynomial_complexity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integer_polynomial_complexity]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (integer_polynomial_complexity_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_monomial_mul_2 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem support_monomial_mul_subset (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, coeff_monomial_mul_2] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem complexity_monomial_mul (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    integer_polynomial_complexity (monomial n a * Q) = a.natAbs * integer_polynomial_complexity Q := by
  rw [complexity_eq_sum_of_support_subset_1 _ (support_monomial_mul_subset n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), integer_polynomial_complexity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial_mul_2]
  simp [Int.natAbs_mul]

private theorem integer_polynomial_complexity_mul_le (P Q : ℤ[X]) :
    integer_polynomial_complexity (P * Q) ≤ integer_polynomial_complexity P * integer_polynomial_complexity Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (integer_polynomial_complexity_sum_le _ _).trans ?_
  rw [integer_polynomial_complexity, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (complexity_monomial_mul _ _ _).le

private def rational_polynomial_bound (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (integer_polynomial_complexity Q : ℚ) ≤ B

private theorem rational_polynomial_bound.rational_bound_monotone {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : rational_polynomial_bound H e B P) (hB : B ≤ B') : rational_polynomial_bound H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem rational_polynomial_bound.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : rational_polynomial_bound H e B P) (h' : rational_polynomial_bound H e B' P') : rational_polynomial_bound H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (integer_polynomial_complexity (Q + Q') : ℚ) ≤ (integer_polynomial_complexity Q + integer_polynomial_complexity Q' : ℕ) := by
        exact_mod_cast integer_polynomial_complexity_add_le Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem rational_polynomial_bound.pol_100 {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, rational_polynomial_bound H e (B i) (f i)) :
    rational_polynomial_bound H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [integer_polynomial_complexity]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem rational_polynomial_bound.expansion_const_mul {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : rational_polynomial_bound H e B P) : rational_polynomial_bound H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, complexity_monomial_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem rational_polynomial_bound.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : rational_polynomial_bound H e B P) : rational_polynomial_bound H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_ne_zero_173 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ h_ne_zero_173, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm]
    ring
  · rw [← monomial_zero_left, complexity_monomial_mul]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem rational_polynomial_bound.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : rational_polynomial_bound H e B P) (h' : rational_polynomial_bound H f B' P') :
    rational_polynomial_bound H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have h_ne_zero_173 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ h_ne_zero_173]
  · calc (integer_polynomial_complexity (Q * Q') : ℚ) ≤ (integer_polynomial_complexity Q * integer_polynomial_complexity Q' : ℕ) := by
          exact_mod_cast integer_polynomial_complexity_mul_le Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem rational_polynomial_bound_one (H : ℕ) : rational_polynomial_bound H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [complexity_eq_sum_of_support_subset_1 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem rational_polynomial_bound.rational_bound_of_scaled_polynomial {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : rational_polynomial_bound H e B (C ((H : ℚ) ^ m) * P)) : rational_polynomial_bound H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_ne_zero_173 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ h_ne_zero_173, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem polynomial_coefficient_estimate_9 : exists_integral_scaled_polynomial := by
  intro H hH
  have hle_101 : 1 ≤ H := by omega
  have h_ne_zero_173 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_le_2500 : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have h_lt_1015 : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ h_ne_zero_173 a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos h_lt_1015 a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → rational_polynomial_height_condition H e P → rational_polynomial_height_condition H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have lie_bracket_eq_zero_of_ne : e' = e + d := by omega
    subst lie_bracket_eq_zero_of_ne
    refine (rational_polynomial_bound.shift hle_101 d h).rational_bound_monotone ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [integer_polynomial_complexity] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [integer_polynomial_complexity]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((rational_polynomial_bound_one H).expansion_const_mul c).shift hle_101 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.rational_bound_monotone ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (rational_polynomial_bound.mul hle_101 hP hQ).rational_bound_monotone ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((rational_polynomial_bound.add hP hQ).shift hle_101 1).rational_bound_monotone ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_lt_1015.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [integer_polynomial_complexity_neg]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((rational_polynomial_bound.expansion_const_mul c hP).shift hle_101 1).rational_bound_monotone ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_lt_1015.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P h_lt_325 h_loc_13903 hP
    obtain ⟨k, hk⟩ := h_loc_13903
    have h := rational_polynomial_bound.expansion_const_mul k hP
    have exists_mvpolynomial_of_bivariate : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [exists_mvpolynomial_of_bivariate] at h
    refine (h.rational_bound_of_scaled_polynomial hle_101 m).rational_bound_monotone ?_
    have global_bound_of_local_estimates_1 : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr h_lt_325
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast global_bound_of_local_estimates_1
    rw [mul_add, hz, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have : (H : ℚ) ^ m ≤ (H : ℚ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp := hzpos (2 * e)
    nlinarith
  ·
    intro e P ⟨Q, hQ, hb⟩
    have hdvd : (Polynomial.X : ℤ[X]) ^ 3 ∣ Q := by
      refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
      have h := congrArg (fun R => Polynomial.coeff R d) hQ
      simpa [coeff_X_pow_mul', show ¬ 3 ≤ d by omega] using h
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hQ
      rw [hQ, mul_smul_comm]
    · rw [Polynomial.X_pow_eq_monomial, complexity_monomial_mul] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB wed_100 k hk
    rw [PowerSeries.coeff_mul]
    have h_loc_5629 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        rational_polynomial_bound H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := rational_polynomial_bound.mul hle_101 (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact wed_100 p.1 p.2 (by omega)) h
    have hs := (rational_polynomial_bound.pol_100 _ _ _ h_loc_5629).shift hle_101 1
    refine hs.rational_bound_monotone ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have val_151 : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) h_lt_1015.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : integer_polynomial_complexity Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ integer_polynomial_complexity (C ((H : ℤ) ^ (E - e)) * Q) := coeff_nat_abs_le_complexity _ _
        _ = H ^ (E - e) * integer_polynomial_complexity Q := by
          rw [← monomial_zero_left, complexity_monomial_mul, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end Corollaries_1
