module
public import P.RationalFiberCardBound_M40494

public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

private theorem factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem dvd_b_of_dvd_invariant_and_a {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ weierstrass_invariant A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_loc_22801 := Nat.prime_iff_prime_int.mp hp
  have h_loc_8971 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases h_loc_22801.dvd_or_dvd h_loc_8971 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact h_loc_22801.dvd_of_dvd_pow h

private theorem dvd_a_of_dvd_invariant_and_b {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ weierstrass_invariant A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have h_loc_22801 := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases h_loc_22801.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact h_loc_22801.dvd_of_dvd_pow h

private theorem factorization_prime_pow_mul_pow {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem prime_exponent_comparison {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (wed_100 : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (h_loc_10644 : ¬ (4 ≤ α ∧ 6 ≤ β)) (valuation_condition_of_analytic_hypotheses : p = 2 → 12 ≤ k) (prime_measure_eq_4 : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu wed_100 hG
    have := valuation_condition_of_analytic_hypotheses rfl
    clear prime_measure_eq_4 hn1 hn2 hab hba hw
    omega
  · norm_num at hu wed_100 hG
    have := prime_measure_eq_4 rfl
    clear valuation_condition_of_analytic_hypotheses hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at wed_100
    clear valuation_condition_of_analytic_hypotheses prime_measure_eq_4
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem finite_count_computation : effective_size_bound := by
  intro h_loc_653 A B h_loc_10644 hA hB hD
  obtain ⟨-, -, -, -, h_loc_15948⟩ := h_loc_653 A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (weierstrass_invariant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have complex_derivative_eq : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have submodule_independence : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : integer_pair_bound_2 A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at complex_derivative_eq ⊢; exact complex_derivative_eq)
  have hgA : (integer_pair_bound_2 A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (integer_pair_bound_2 A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [integer_pair_bound_2, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (left_integer_parameter A B).natAbs * integer_pair_bound_2 A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (right_integer_parameter A B).natAbs * integer_pair_bound_2 A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (integer_pair_weight_1 A B).natAbs * integer_pair_bound_2 A B = (weierstrass_invariant A B).natAbs := by
    have h : integer_pair_weight_1 A B * integer_pair_bound_2 A B = weierstrass_invariant A B := by
      rw [integer_pair_weight_1, add_mul, left_integer_parameter, right_integer_parameter, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, weierstrass_invariant]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (integer_pair_indices A B).1 * (integer_pair_indices A B).2 * ((integer_pair_indices A B).1 + (integer_pair_indices A B).2) =
      (left_integer_parameter A B).natAbs * (right_integer_parameter A B).natAbs * (integer_pair_weight_1 A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [h_loc_15948, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (left_integer_parameter A B).natAbs
  set V := (right_integer_parameter A B).natAbs
  set W := (integer_pair_weight_1 A B).natAbs
  set g := integer_pair_bound_2 A B
  have h_loc_10578 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ complex_derivative_eq)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ submodule_independence)
  have h_ne_zero_699 : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have h_ne_zero_1022 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero h_loc_10578 hV0) h_ne_zero_699
  have hr : naturalRadical_1 (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : integral_height A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : integer_pair_modulus A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have tan_101 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 tan_101, tan_101]
  have hK : combined_arithmetic_bound ≠ 0 := by norm_num [combined_arithmetic_bound]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have h_loc_7842 : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero h_loc_10578 hV0) h_ne_zero_699, Nat.factorization_mul h_loc_10578 hV0]
    rfl
  have h_iff_60 : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization h_ne_zero_1022, h_loc_7842]
  have h_loc_19913 : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have h_loc_1568 : (naturalRadical_1 (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (naturalRadical_1 (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [naturalRadical_1, factorization_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => h_iff_60.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hlo_166 : (integral_height A B).factorization p ≤ 1 ∧ (1 ≤ (integral_height A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [integral_height, factorization_prod_primes fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, h_loc_9963⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, h_iff_60] at h_loc_9963
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← factorization_prime_pow_mul_pow Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul h_loc_10578 hg, Finsupp.add_apply]
  have h_ne_zero_128 : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← factorization_prime_pow_mul_pow Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have h_mem_1994 : W.factorization p + g.factorization p = (weierstrass_invariant A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul h_ne_zero_699 hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd complex_derivative_eq submodule_independence, Finsupp.inf_apply]
  rw [factorization_prime_pow_mul_pow Nat.prime_two 2 3 ha,
    factorization_prime_pow_mul_pow Nat.prime_three 3 2 hb] at hfg
  have h_loc_13533 : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, abv_100⟩
    have h_loc_2751 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have h_ne_zero_575 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr abv_100)
    push_cast at h_loc_2751 h_ne_zero_575
    exact h_loc_10644 p hp ⟨h_loc_2751, h_ne_zero_575⟩
  have hK2 : p = 2 → 12 ≤ combined_arithmetic_bound.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have h_loc_1336 : p = 3 → 14 ≤ combined_arithmetic_bound.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have h_loc_4293 : 5 ≤ p → 1 ≤ (weierstrass_invariant A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ integer_pair_modulus A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (weierstrass_invariant A B).natAbs.factorization p →
      1 ≤ (integer_pair_modulus A B).factorization p := fun h5 hδ => by
    have h := h_loc_4293 h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (weierstrass_invariant A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (integer_pair_modulus A B).factorization p :=
    fun h5 hδ hα => by
      have h := h_loc_4293 h5 hδ
      rw [ite_eq_left ((h_loc_19913 hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (weierstrass_invariant A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (h_loc_19913 hB).mp (dvd_b_of_dvd_invariant_and_a hp h5 ((h_loc_19913 hD).mpr hδ) ((h_loc_19913 hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (weierstrass_invariant A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (h_loc_19913 hA).mp (dvd_a_of_dvd_invariant_and_b hp h5 ((h_loc_19913 hD).mpr hδ) ((h_loc_19913 hB).mpr hβ))
  have h_le_3848 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact prime_exponent_comparison (by omega) h_loc_1568 hlo_166 hfU h_ne_zero_128 h_mem_1994 hfg h_loc_13533 hK2 h_loc_1336 hN1 hN2 hAB hBA

end Corollaries_1.PrimeWeights_3
