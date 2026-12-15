module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 MonoidAlgebra

private theorem invariant_sq_dvd_of_not_prime_pair {p : ℕ} {A B : ℤ}
    (h : ¬ prime_pair_condition p A B) : (p : ℤ) ^ 2 ∣ weierstrass_invariant A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [prime_pair_condition] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem alternate_prime_condition_of_not_primary {p : ℕ} {A B : ℤ} (h : ¬ prime_pair_condition p A B) :
    prime_pair_condition_2 p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [prime_pair_condition] using h
  exact Or.inr ⟨invariant_sq_dvd_of_not_prime_pair h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def local_prime_factor (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (prime_power_weight f p e A B) (prime_power_residue p e A B : ℝ)

private theorem local_factor_zero_eq_one (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : local_prime_factor f A B p 0 = 1 := by
  simp [local_prime_factor, prime_power_weight, prime_power_residue, one_def]

private theorem prod_local_factors_eq_single (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (local_prime_factor f A B) = single (counting_estimate f n A B) (integer_pair_expression n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (prime_power_weight f p e A B) (prime_power_residue p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [counting_estimate, integer_pair_expression, Finsupp.prod]

private noncomputable def triple_coordinate_term (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem coordinate_term_single (φ : ℝ → ℝ) (v a : ℝ) :
    triple_coordinate_term φ (single v a) = a * φ v := by
  simp [triple_coordinate_term, coeff_single, Finsupp.linearCombination_single]

private theorem triple_coordinate_term_sum {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : triple_coordinate_term φ (∑ i ∈ s, x i) = ∑ i ∈ s, triple_coordinate_term φ (x i) := by
  simp [triple_coordinate_term, coeff_sum, map_sum]

private theorem local_bound_power_dvd_scaled_invariant (hI : finite_prime_condition_8) {A B : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : prime_pair_condition_2 p A B) :
    p ^ (local_prime_bound_1 p A B + 2) ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3 := by
  obtain ⟨blo_104, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, h_loc_2391⟩ := hloc p hp
  have hpi : p ^ local_prime_bound_1 p A B ∣ (weierstrass_invariant A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (integer_pair_bound A B) p).trans (Dvd.intro_left _ blo_104)
  rw [pow_add]
  by_cases h5 : p < 5
  · have h_loc_21707 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul h_loc_21707 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : local_prime_bound_1 p A B ≠ 0 := by have := (h_loc_2391 (by omega)).mp hs; omega
    have h_loc_2611 : p ∣ (weierstrass_invariant A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (weierstrass_invariant A B).natAbs ^ 3 = (weierstrass_invariant A B).natAbs * (weierstrass_invariant A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd h_loc_2611 2)) 36

private theorem local_factor_sum_truncation (hI : finite_prime_condition_8) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (weierstrass_invariant A B).natAbs ^ 3).factorization p + 1),
        local_prime_factor f A B p e =
      single ((p : ℝ) ^ local_prime_bound_1 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (prop_indicator (prime_pair_condition p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (weierstrass_invariant A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, wed_100⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [wed_100, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : prime_pair_condition_2 p A B
  · have hlt : local_prime_bound_1 p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (local_bound_power_dvd_scaled_invariant hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [local_prime_factor, prime_power_residue, Ne.symm he]]
    have h1 : prime_power_residue p 1 A B = -1 := by simp [prime_power_residue, hs]
    have h2 :
        (prime_power_residue p (local_prime_bound_1 p A B + 2) A B : ℝ) = prop_indicator (prime_pair_condition p A B) := by
      unfold prime_power_residue prop_indicator
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : prime_pair_condition p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : prime_power_weight f p (local_prime_bound_1 p A B + 1 + 1) A B =
        (p : ℝ) ^ local_prime_bound_1 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [prime_power_weight]
    have h4 : prime_power_weight f p 1 A B = 1 ∧ prime_power_weight f p 0 A B = 1 ∧ prime_power_residue p 0 A B = 1 := by
      simp [prime_power_weight, prime_power_residue]
    simp only [local_prime_factor, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : local_prime_bound_1 p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : prime_pair_condition p A B := fun h ↦ hs (alternate_prime_condition_of_not_primary (not_not.mpr h))
    simp [local_prime_factor, prime_power_residue, prime_power_weight, hs, h5, h0, hr, prop_indicator]

private theorem prod_prime_indicators_eq_szpiro_indicator {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) :
    ∏ p ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).primeFactors, prop_indicator (prime_pair_condition p A B) =
      prop_indicator (szpiro_pair_condition A B) := by
  have hM : 36 * (weierstrass_invariant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : szpiro_pair_condition A B
  · rw [prop_indicator, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [prop_indicator,
        ite_eq_left (show prime_pair_condition p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [prop_indicator, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ prime_pair_condition p A B := by
      simpa [szpiro_pair_condition, prime_pair_condition] using h
    have h_loc_2611 : p ∣ (weierstrass_invariant A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (invariant_sq_dvd_of_not_prime_pair hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (h_loc_2611.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [prop_indicator, ite_eq_right hnr]

private theorem normalized_local_product_identity (hI : finite_prime_condition_8) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) :
    ∏ p ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ local_prime_bound_1 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|weierstrass_invariant A B| : ℤ) : ℝ) / integer_pair_bound_1 f A B := by
  set M := 36 * (weierstrass_invariant A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨blo_104, hloc⟩ := hI A B hD
  have h_loc_16021 : integer_pair_bound A B ≠ 0 := right_ne_zero_of_mul (blo_104.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have lie_103 : integer_pair_modulus A B ≠ 0 :=
    left_ne_zero_of_mul (blo_104.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have h_loc_2800 : integer_pair_bound A B ∣ M :=
    ((Dvd.intro_left _ blo_104).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have h_inj_35 : ∏ p ∈ M.primeFactors, p ^ local_prime_bound_1 p A B = integer_pair_bound A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self h_loc_16021]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono h_loc_2800 hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have h_mem_1045 : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have h_mem_1326 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ local_prime_bound_1 p A B = integer_pair_bound A B := by
    exact_mod_cast h_inj_35
  rw [Finset.prod_div_distrib, h_mem_1045, h_mem_1326, ← Int.natCast_natAbs, ← blo_104, integer_pair_bound_1]
  push_cast
  field_simp

theorem prime_factor_sum_identity : prime_factor_estimate := by
  intro hI hP f A B hD φ
  have hM : 36 * (weierstrass_invariant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (local_prime_factor f A B) (local_factor_zero_eq_one f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ local_factor_sum_truncation hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).divisors,
        (integer_pair_expression n A B : ℝ) * φ (counting_estimate f n A B)
      = triple_coordinate_term φ (∑ n ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).divisors,
          n.factorization.prod (local_prime_factor f A B)) := by
        simp only [triple_coordinate_term_sum, prod_local_factors_eq_single, coordinate_term_single]
    _ = _ := by
        rw [key, coordinate_term_single, prod_prime_indicators_eq_szpiro_indicator hD, normalized_local_product_identity hI f hD]

end Corollaries_1.ConductorCount_1
