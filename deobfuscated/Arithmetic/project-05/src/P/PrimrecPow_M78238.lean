module
public import P.PolynomialBoundSpec_M16620
public import P.LogParameterIntegrality_M95130
public import P.FactorCoeffAbsLe_M15746
public import P.ExistsBoundedIntegerLift_M77241
public import P.AbsResultantLe_M04569

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial AbcStatement_1

def uniform_prime_bound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], 3 ≤ integer_polynomial_size_1 f → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, f.eval n ≠ 0 → integer_ideal_condition (f.eval n) → |n| ≤ (B f.natDegree H : ℤ)

def prime_polynomial_cutoff (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * polynomial_data_size_bound e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

private theorem radical_sq_dvd_scaled_product {a b m K R x y : ℤ} (hab : a * b = K * m) (hxy : x * a + y * b = R)
    (hm : integer_ideal_condition m) : naturalRadical_1 a.natAbs ^ 2 ∣ (a * (K * R) ^ 2).natAbs := by
  rw [← Int.natCast_dvd, naturalRadical_1]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
  · exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)).pow
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    by_cases h_loc_5254 : (p : ℤ) ∣ K * R
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h_loc_5254 2) a
    · have hK : ¬(p : ℤ) ∣ K := fun h => h_loc_5254 (dvd_mul_of_dvd_left h R)
      have hR : ¬(p : ℤ) ∣ R := fun h => h_loc_5254 (dvd_mul_of_dvd_right h K)
      have projection_intertwines_matrix : (p : ℤ) ∣ m := by
        have : (p : ℤ) ∣ K * m := by rw [← hab]; exact dvd_mul_of_dvd_left hpa b
        exact (hpr.dvd_or_dvd this).resolve_left hK
      have hp2 : (p : ℤ) ^ 2 ∣ a * b := by rw [hab]; exact dvd_mul_of_dvd_right (hm p hpp projection_intertwines_matrix) K
      have hpb : ¬(p : ℤ) ∣ b := fun h => hR (by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right h y))
      have hcop : IsCoprime ((p : ℤ) ^ 2) b :=
        (hpr.irreducible.coprime_iff_not_dvd.mpr hpb).pow_left
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hp2) _

private theorem nat_abs_eval_le (P : ℤ[X]) {n : ℤ} (hn : n ≠ 0) :
    (P.eval n).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n.natAbs ^ P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr hn)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem nat_abs_le_pow_two_of_exp_bound {x : ℤ} {H : ℕ} (h : |x| ≤ (H : ℤ)) : x.natAbs ≤ H := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem prime_polynomial_estimate_of_integral_bound {K : ℕ → ℕ → ℕ → ℕ} (h : ternary_polynomial_bound_spec K) :
    uniform_prime_bound (prime_polynomial_cutoff K) := by
  intro f hf H hH n pairing_neg_left ten_101
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp [integer_polynomial_size_1] at hf
  obtain ⟨A, B, hAB, hcop, hsep, exists_weighted_homogeneous_monic_relation⟩ := exists_integral_separable_factorization f hf
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e := ⟨_, rfl⟩
  obtain ⟨H', h_le_7456⟩ : ∃ H', 2 ^ e * (e + 1) * H = H' := ⟨_, rfl⟩
  rw [he, prime_polynomial_cutoff, h_le_7456]
  have h_ne_zero_861 : A ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by rw [← hAB, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by rw [← hAB, mul_zero])
  have h_loc_16393 : A.natDegree + B.natDegree = e := by rw [← he, ← hAB, natDegree_mul h_ne_zero_861 hB0]
  have h_loc_13737 := factor_coeff_abs_le eq_zero_of_rat_mul_integral hAB he.le hH
  have hBc := factor_coeff_abs_le eq_zero_of_rat_mul_integral ((mul_comm B A).trans hAB) he.le hH
  rw [h_le_7456] at h_loc_13737 hBc
  obtain ⟨U, V, R, hR, h_loc_14013, hUV⟩ :=
    coprime_polynomial_size_estimate hcop (by omega : A.natDegree ≤ e) (by omega) h_loc_13737 hBc
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [abs_zero]
    positivity
  have hxy : U.eval n * A.eval n + V.eval n * B.eval n = R := by simpa using congrArg (eval n) hUV
  have hab : A.eval n * B.eval n = 1 * f.eval n := by rw [one_mul, ← eval_mul, hAB]
  have ha : A.eval n ≠ 0 := fun h0 => pairing_neg_left (by rw [← hAB, eval_mul, h0, zero_mul])
  have h_le_4690 : naturalRadical_1 (A.eval n).natAbs ^ 2 ≤ (A.eval n).natAbs * R.natAbs ^ 2 := by
    have hpos : 0 < (A.eval n * (1 * R) ^ 2).natAbs :=
      Int.natAbs_pos.mpr (by rw [one_mul]; exact mul_ne_zero ha (pow_ne_zero 2 hR))
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.le_of_dvd hpos (radical_sq_dvd_scaled_product hab hxy ten_101)
  have hb := h A hsep H' 3 h_loc_13737 n hn ha
  have h_le_3817 : (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [h_le_3817, show |(n : ℝ)| = (n.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]] at hb
  have hX1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have h_loc_6729 : ((n.natAbs : ℝ) ^ ((A.natDegree : ℝ) - 1 - 1 / 4)) ^ 4 =
      (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ (4 * A.natDegree - 5)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have log_height_nat_cast_le_finrank_mul : n.natAbs ^ (4 * A.natDegree - 5) ≤ (K A.natDegree H' 3 * naturalRadical_1 (A.eval n).natAbs) ^ 4 := by
    have h_loc_17422 : (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) ≤
        ((K A.natDegree H' 3 : ℝ) * (naturalRadical_1 (A.eval n).natAbs : ℝ)) ^ 4 := by
      rw [← h_loc_6729]
      exact pow_le_pow_left₀ (by positivity) hb 4
    exact_mod_cast h_loc_17422
  have h_le_1872 : K A.natDegree H' 3 ≤ ∑ a ∈ Finset.range (e + 1), K a H' 3 :=
    Finset.single_le_sum (f := fun a => K a H' 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hS : ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs ≤ (e + 1) * H' :=
    calc _ ≤ ∑ _i ∈ Finset.range (A.natDegree + 1), H' :=
          Finset.sum_le_sum fun i _ => nat_abs_le_pow_two_of_exp_bound (h_loc_13737 i)
      _ = (A.natDegree + 1) * H' := by simp
      _ ≤ (e + 1) * H' := Nat.mul_le_mul_right _ (by omega)
  have hRb : R.natAbs ≤ polynomial_data_size_bound e H' := nat_abs_le_pow_two_of_exp_bound h_loc_14013
  have hAn := nat_abs_eval_le A hn
  have h_loc_3471 : n.natAbs ^ (2 * A.natDegree) * n.natAbs ^ (2 * A.natDegree - 5) ≤
      n.natAbs ^ (2 * A.natDegree) * (((e + 1) * H') ^ 2 * polynomial_data_size_bound e H' ^ 4 *
        (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4) :=
    calc _ = n.natAbs ^ (4 * A.natDegree - 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ (K A.natDegree H' 3 * naturalRadical_1 (A.eval n).natAbs) ^ 4 := log_height_nat_cast_le_finrank_mul
      _ = K A.natDegree H' 3 ^ 4 * (naturalRadical_1 (A.eval n).natAbs ^ 2) ^ 2 := by ring
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 * ((A.eval n).natAbs * R.natAbs ^ 2) ^ 2 := by
          gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs) * n.natAbs ^ A.natDegree *
            R.natAbs ^ 2) ^ 2 := by gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((e + 1) * H' * n.natAbs ^ A.natDegree * polynomial_data_size_bound e H' ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left h_loc_3471 (pow_pos (Int.natAbs_pos.mpr hn) _)
  have h3 : n.natAbs ≤ n.natAbs ^ (2 * A.natDegree - 5) := Nat.le_self_pow (by omega) _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3.trans h2

theorem dedekind_condition_of_polynomial_prime_bound {B : ℕ → ℕ → ℕ} (h : uniform_prime_bound B) : finite_powerful_polynomial_values_preimage := by
  intro f hf
  have hH : ∀ i, |f.coeff i| ≤ ((∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs : ℕ) : ℤ) := by
    intro i
    rw [← Int.natCast_natAbs, Nat.cast_le]
    by_cases hi : i ≤ f.natDegree
    · exact Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  exact (Set.finite_Icc _ _).subset fun n ⟨pairing_neg_left, hp⟩ => abs_le.mp (h f hf _ hH n pairing_neg_left hp)

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a q => q.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a m => by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, ih]

private theorem primrec_factorial_1 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (f := fun m q => (m + 1) * q)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq fun m => by
      induction m with
      | zero => simp
      | succ m ih => simp [Nat.factorial_succ, ih]

private theorem computable_sum_range_3 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable₂ fun m H : ℕ => ∑ a ∈ Finset.range m, g a H :=
  (Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ => 0) (h := fun p q => q.2 + g q.1 p.2)
    Computable.fst (Computable.const 0)
    ((Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))).of_eq
    fun p => by
      obtain ⟨m, H⟩ := p
      induction m with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]

theorem computable_finset_growth_bound {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (prime_polynomial_cutoff K) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have ten_101 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec_pow.to_comp
  have he : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have he1 : Computable fun p : ℕ × ℕ => p.1 + 1 := Computable.succ.comp he
  have h_le_7456 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 :=
    hmul.comp (hmul.comp (ten_101.comp (Computable.const 2) he) he1) Computable.snd
  have h_loc_809 : Computable fun p : ℕ × ℕ => 2 * p.1 := hmul.comp (Computable.const 2) he
  have h_loc_8013 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 + 1 := Computable.succ.comp h_le_7456
  have h_loc_3421 : Computable fun p : ℕ × ℕ =>
      (2 * p.1).factorial * (2 ^ p.1 * (p.1 + 1) * p.2 + 1) ^ (2 * p.1 + 1) :=
    hmul.comp (primrec_factorial_1.to_comp.comp h_loc_809) (ten_101.comp h_loc_8013 (Computable.succ.comp h_loc_809))
  have h_loc_9115 : Computable fun p : ℕ × ℕ => polynomial_data_size_bound p.1 (2 ^ p.1 * (p.1 + 1) * p.2) := by
    unfold polynomial_data_size_bound
    exact h_loc_3421
  have hsum := computable_sum_range_3 (g := fun a H => K a H 3)
    (hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd (Computable.const 3))))
  have h_le_1872 : Computable fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.range (p.1 + 1), K a (2 ^ p.1 * (p.1 + 1) * p.2) 3 := hsum.comp he1 h_le_7456
  exact hmul.comp (hmul.comp (ten_101.comp (hmul.comp he1 h_le_7456) (Computable.const 2))
    (ten_101.comp h_loc_9115 (Computable.const 4))) (ten_101.comp h_le_1872 (Computable.const 4))

end Corollaries_1
