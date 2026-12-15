module

public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open Real

private theorem prime_sq_dvd_invariant_of_dvd {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ weierstrass_invariant A B) : (p : ℤ) ^ 2 ∣ weierstrass_invariant A B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_loc_16880 : (p : ℤ) ^ 2 ∣ A ^ 3 := (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hA 3)
  have h_loc_5807 : (p : ℤ) ∣ 27 * B ^ 2 := by
    have := dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA (by norm_num : 3 ≠ 0)) 4)
    simpa [weierstrass_invariant] using this
  have hB : (p : ℤ) ∣ B := by
    rcases hpz.dvd_or_dvd h_loc_5807 with h | h
    · have h_loc_8971 : p ∣ 3 ^ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_loc_8971)
      omega
    · exact hpz.dvd_of_dvd_pow h
  exact dvd_add (dvd_mul_of_dvd_right h_loc_16880 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)

private theorem pair_modulus_dvd_abs_invariant {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) :
    integer_pair_modulus A B ∣ (weierstrass_invariant A B).natAbs := by
  set N := (weierstrass_invariant A B).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hD
  calc integer_pair_modulus A B ∣ ∏ p ∈ N.primeFactors with 5 ≤ p, p ^ N.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨⟨hpp, h_loc_6042, -⟩, h5⟩ := Finset.mem_filter.mp hp |>.imp_left Nat.mem_primeFactors.mp
        split_ifs with hA
        · have hsq := Int.natAbs_dvd_natAbs.mpr
            (prime_sq_dvd_invariant_of_dvd hpp h5 hA (Int.ofNat_dvd_left.mpr h_loc_6042))
          rw [Int.natAbs_pow, Int.natAbs_natCast] at hsq
          exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN).mp hsq)
        · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hN h_loc_6042).ne'
    _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = N := Nat.prod_factorization_pow_eq_self hN

private theorem large_coeff_invariant_bound {σ A B : ℤ} {X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 1 ≤ X)
    (h_loc_10644 : szpiro_pair_condition A B) (hpos : 0 < σ * weierstrass_invariant A B)
    (hle : ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ X) (hA : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    model_range_condition X (X ^ 2) A B := by
  have habs : |weierstrass_invariant A B| = σ * weierstrass_invariant A B := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hDX : ((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ X := habs ▸ hle
  have h_le_5875 : X ≤ X ^ 2 := by nlinarith
  have hD0 : weierstrass_invariant A B ≠ 0 := by rintro h; simp [h] at hpos
  push_cast at hA
  have h_ne_zero_861 : A ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, abs_zero] at hA
    nlinarith
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h4 : |weierstrass_invariant A 0| = 4 * |A| ^ 3 := by simp [weierstrass_invariant, abs_mul, abs_pow]
    rw [h4] at hDX
    push_cast at hDX
    nlinarith [pow_nonneg (abs_nonneg (A : ℝ)) 3]
  refine ⟨h_loc_10644, h_ne_zero_861, hB0, hD0, ?_, ?_⟩
  · have h1 : integer_pair_modulus A B ≤ (weierstrass_invariant A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (pair_modulus_dvd_abs_invariant hD0)
    calc (integer_pair_modulus A B : ℝ) ≤ ((weierstrass_invariant A B).natAbs : ℝ) := by exact_mod_cast h1
      _ = ((|weierstrass_invariant A B| : ℤ) : ℝ) := by rw [Nat.cast_natAbs]
      _ ≤ X := hDX
  · calc X ^ 2 ≤ |(A : ℝ)| ^ 3 := hA.le
      _ = ((A.natAbs ^ 3 : ℕ) : ℝ) := by push_cast [Nat.cast_natAbs]; rfl
      _ ≤ integer_pair_scale A B := by exact_mod_cast le_max_left _ _

theorem finite_measure_count_bound : finite_measure_condition_30 := by
  intro C hC σ hσ n X hX S hS
  have h_loc_24386 : 0 < X := zero_lt_one.trans_le hX
  have hbound := hC n X (X ^ 2) hX (one_le_pow₀ hX) S fun q hq =>
    large_coeff_invariant_bound hσ hX (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2
  calc (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X ^ 2) ^ (-(1 : ℝ) / 6) := hbound
    _ = C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
      rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul h_loc_24386.le, ← rpow_add h_loc_24386]
      congr 2
      push_cast
      ring

end Corollaries_1.PrimeWeights_3
