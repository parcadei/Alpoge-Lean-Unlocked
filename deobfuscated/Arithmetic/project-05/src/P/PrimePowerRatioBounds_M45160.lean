module
public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private def local_polynomial_bound (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def int_polynomial_real_estimate (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, local_polynomial_bound f k p

private theorem polynomial_modulus_bound_le (f : ℤ[X]) (q : ℕ) : polynomial_modulus_bound f q ≤ q := by
  unfold polynomial_modulus_bound
  exact (card_filter_le _ _).trans (card_range q).le

private theorem prime_power_ratio_bounds (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := polynomial_modulus_bound_le f (p ^ k)
  exact_mod_cast this

private theorem local_polynomial_bound_nonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ local_polynomial_bound f k p :=
  sub_nonneg.2 (prime_power_ratio_bounds f k hp).2

private theorem local_polynomial_bound_le_one (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    local_polynomial_bound f k p ≤ 1 :=
  sub_le_self _ (prime_power_ratio_bounds f k hp).1

private theorem prime_power_density_le (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : polynomial_modulus_bound f (p ^ k) ≤ r) :
    (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have harnack_imaginary_part := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 harnack_imaginary_part), mul_nonneg ha0 hs0]

private theorem prime_polynomial_estimate_mem_unit_interval (f : ℤ[X]) (k z : ℕ) :
    0 ≤ int_polynomial_real_estimate f k z ∧ int_polynomial_real_estimate f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => local_polynomial_bound_nonneg f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => local_polynomial_bound_nonneg f k (mem_filter.1 hp).2)
      fun _ hp => local_polynomial_bound_le_one f k (mem_filter.1 hp).2⟩

private theorem prime_polynomial_estimate_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    int_polynomial_real_estimate f k w ≤ int_polynomial_real_estimate f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold int_polynomial_real_estimate
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact local_polynomial_bound_nonneg f k (mem_filter.1 hp).2
  · exact local_polynomial_bound_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact local_polynomial_bound_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem sum_inv_sq_le_inv_sub_inv (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n hme_111 ih =>
    rw [sum_Ioc_succ_top hme_111]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans hme_111
    have exists_square_parameter_configuration : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_inv_sq_le_inv_2 (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := sum_inv_sq_le_inv_sub_inv z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem prime_polynomial_main_term_bound : prime_polynomial_uniformity_condition := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, h_le_3096, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have h_loc_11281 : D.natAbs ≤ coefficient_height_power_bound d H := by
    rw [Int.abs_eq_natAbs] at h_le_3096
    exact_mod_cast h_le_3096
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have coordinate_height_bound_one : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_height_bound_one
  have h_lt_573 : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ int_polynomial_real_estimate f k z - ⨅ w : ℕ, int_polynomial_real_estimate f k w ∧
    int_polynomial_real_estimate f k z - ⨅ w : ℕ, int_polynomial_real_estimate f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (int_polynomial_real_estimate f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (prime_polynomial_estimate_mem_unit_interval f k w).1
  have hei_109 : ∀ w, int_polynomial_real_estimate f k z - (d : ℝ) / z ≤ int_polynomial_real_estimate f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := prime_polynomial_estimate_antitone f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : int_polynomial_real_estimate f k w =
        int_polynomial_real_estimate f k z * ∏ p ∈ T, local_polynomial_bound f k p := by
      unfold int_polynomial_real_estimate
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have h_mem_420 : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have h_loc_12721 : ∀ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := h_mem_420 p hp
      have h_loc_2611 : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact prime_power_density_le f hk hpp (hR f u v D p k hpp (by omega) hUV h_loc_2611)
    have hsum : ∑ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_loc_12721
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := h_mem_420 p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_inv_2 z coordinate_height_bound_one w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have height_bound_prod : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, local_polynomial_bound f k p := by
      have := one_sub_sum_le_prod T
        (fun p => (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (prime_power_ratio_bounds f k (h_mem_420 p hp).1).1)
        (fun p hp => (prime_power_ratio_bounds f k (h_mem_420 p hp).1).2)
      unfold local_polynomial_bound
      linarith
    obtain ⟨hP0, hP1⟩ := prime_polynomial_estimate_mem_unit_interval f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left height_bound_prod hP0
    have h2 : int_polynomial_real_estimate f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left h_lt_573 hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf hei_109
  linarith

end Corollaries_1.power_nonresonance
