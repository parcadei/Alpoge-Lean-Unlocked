module
public import P.PrimeSqDvdProgressionTerm_M70379
public import P.RadicalSqLeOfSquareDvd_M95054
public import P.ProgressionProductLe_M09582
public import P.ExistsPrimeRichInterval_M10770
public import P.RadicalLowerBoundOfCoprime_M41898
public import P.ManySmallFactorsOfProductBound_M61207

@[expose] public section

noncomputable section

namespace Corollaries_1

open AbcStatement_1

private lemma radical_one_le_one : naturalRadical_1 1 ≤ 1 := by
  simp [naturalRadical_1]

private lemma radical_mul_le_1 (x y : ℕ) : naturalRadical_1 (x * y) ≤ naturalRadical_1 x * naturalRadical_1 y := by
  have hpos : ∀ m : ℕ, 0 < naturalRadical_1 m := fun m =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h0 : naturalRadical_1 0 = 1 := by simp [naturalRadical_1]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, h0, one_mul]
    exact hpos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, h0, mul_one]
    exact hpos x
  have hu := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← hu]
  exact Nat.le_mul_of_pos_right _ hi

theorem eventually_combinatorial_bound_sq_lt_cube (hF : separable_polynomial_radical_lower_bound) : ∃ k₁ : ℕ, ∀ n d k y l : ℕ,
    admissible_counting_parameters n d k y l → k₁ ≤ k → combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3 := by
  obtain ⟨c, hc, hcb⟩ := radical_lower_bound_of_coprime hF 600 30 (ε := 1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := many_small_factors_of_product_bound
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) ^ 55 / c ^ 2)
  refine ⟨max K (max B 1), fun n d k y l h hk => ?_⟩
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_le_2489 : K ≤ k := le_of_max_le_left hk
  have h_le_3745 : B ≤ k := (le_max_left B 1).trans (le_of_max_le_right hk)
  have val_151 : 1 ≤ k := (le_max_right B 1).trans (le_of_max_le_right hk)
  by_contra hlt
  rw [not_lt] at hlt
  set H := combinatorial_bound n d k with h_arg_11003
  have h_loc_17746 : ∀ i < k, n + i * d ≤ H := fun i hi => by
    simp only [h_arg_11003, combinatorial_bound]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) n
  have h_loc_3057 : k ≤ H := by
    have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [h_arg_11003, combinatorial_bound]
    omega
  set a := k - k / 2 with ha
  have hak : a + k / 2 = k := by omega
  set r : ℕ → ℕ := fun i => finite_family_size_bound_3 k (n + i * d) with hr
  have h_loc_24420 : ∀ i, 0 < r i := fun i =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
  have height_bound_prod : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k := by
    have := progression_product_le k a (k / 2) hnd
    rwa [hak] at this
  have hcard : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    omega
  have hlo_168 := hK k h_le_2489 (Finset.Ico a k) r hcard (fun i _ => h_loc_24420 i) height_bound_prod
  set G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6) with hG
  obtain ⟨j, hj, h_arg_4224⟩ := exists_prime_rich_interval (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by norm_num) (Finset.filter_subset _ _) (by
      have : (k - a) / 600 = k / 1200 := by
        rw [show k - a = k / 2 by omega, Nat.div_div_eq_div_mul]
      rw [this]
      simpa using hlo_168)
  obtain ⟨T, h_mem_2282, hTcard⟩ := Finset.exists_subset_card_eq h_arg_4224
  have hT : ∀ i ∈ T, i < k ∧ r i ^ 5 ≤ k ^ 6 ∧ j ≤ i ∧ i < j + 600 := by
    intro i hi
    have := h_mem_2282 hi
    simp only [hG, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  set s := T.image (fun i => i - j) with hs
  have hinj : Set.InjOn (fun i => i - j) T := by
    intro x hx z hz hxz
    have := (hT x hx).2.2.1
    have := (hT z hz).2.2.1
    simp only at hxz
    omega
  have hscard : s.card = 30 := by
    rw [hs, Finset.card_image_of_injOn hinj, hTcard]
  have h_ne_zero_245 : s ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have := hT i hi
    rw [Finset.mem_range]
    omega
  set a' := n + j * d with ha'
  have h_lt_107 : 0 < a' := by omega
  have hcop : a'.Coprime d := (Nat.coprime_add_mul_right_left n d j).2 hnd
  have hei_109 := hcb s h_ne_zero_245 hscard a' d h_lt_107 hd hcop
  have h_mem_1146 : ∏ t ∈ s, (a' + t * d) = ∏ i ∈ T, (n + i * d) := by
    rw [hs, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hT i hi).2.2.1
    rw [ha', add_assoc, ← add_mul, Nat.add_sub_cancel' this]
  set R := naturalRadical_1 (∏ i ∈ T, (n + i * d)) with hR
  have h_loc_1568 : ∀ i ∈ T, naturalRadical_1 (n + i * d) ^ 10 ≤ k ^ 6 * H ^ 5 := by
    intro i hi
    obtain ⟨hik, hri, -, -⟩ := hT i hi
    have hsq := radical_sq_le_of_square_dvd (K := k) (m := n + i * d) (by omega)
      (fun p hp hkp hpd => prime_sq_dvd_progression_term h hp hkp hik hpd)
    calc naturalRadical_1 (n + i * d) ^ 10 = (naturalRadical_1 (n + i * d) ^ 2) ^ 5 := by ring
      _ ≤ (r i * H) ^ 5 := Nat.pow_le_pow_left (hsq.trans (Nat.mul_le_mul_left _ (h_loc_17746 i hik))) 5
      _ = r i ^ 5 * H ^ 5 := by ring
      _ ≤ k ^ 6 * H ^ 5 := Nat.mul_le_mul_right _ hri
  have hP : (∏ i ∈ T, naturalRadical_1 (n + i * d)) ^ 10 ≤ (k ^ 6 * H ^ 5) ^ 30 := by
    rw [← Finset.prod_pow, ← hTcard, ← Finset.prod_const]
    exact Finset.prod_le_prod h_loc_1568
  have hR1 : R ≤ ∏ i ∈ T, naturalRadical_1 (n + i * d) :=
    Finset.le_prod_of_submultiplicative naturalRadical_1 radical_one_le_one radical_mul_le_1 T _
  have h_le_6129 : k ^ 180 ≤ H ^ 120 :=
    calc k ^ 180 = (k ^ 3) ^ 60 := by ring
      _ ≤ (H * H) ^ 60 := Nat.pow_le_pow_left hlt 60
      _ = H ^ 120 := by ring
  have height_linear_forms_le : R ^ 10 ≤ (H ^ 27) ^ 10 :=
    calc R ^ 10 ≤ (∏ i ∈ T, naturalRadical_1 (n + i * d)) ^ 10 := Nat.pow_le_pow_left hR1 10
      _ ≤ (k ^ 6 * H ^ 5) ^ 30 := hP
      _ = k ^ 180 * H ^ 150 := by ring
      _ ≤ H ^ 120 * H ^ 150 := Nat.mul_le_mul_right _ h_le_6129
      _ = (H ^ 27) ^ 10 := by ring
  have h_loc_1282 : R ≤ H ^ 27 := le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) height_linear_forms_le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((30 : ℕ) : ℝ) - 2 - 1 / 2 = (55 / 2 : ℝ) := by norm_num
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_mem_1146] at hei_109
  set M := max (a' : ℝ) (d : ℝ) with hM
  have first_period_eq : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul first_period_eq]
    norm_num
  have h_loc_15205 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_loc_1282
  have h1 : c ^ 2 * M ^ 55 ≤ (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ c * M ^ (55 / 2 : ℝ) := mul_nonneg hc.le (Real.rpow_nonneg first_period_eq _)
    have := pow_le_pow_left₀ hlhs (hei_109.trans h_loc_15205) 2
    calc c ^ 2 * M ^ 55 = (c * M ^ (55 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ ((H : ℝ) ^ 27) ^ 2 := this
      _ = (H : ℝ) ^ 54 := by ring
  have h_loc_13632 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_arg_11003, combinatorial_bound, ha']
    nlinarith
  have h_loc_19845 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_loc_13632
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : c ^ 2 * (H : ℝ) ^ 55 ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_loc_19845 55
    calc c ^ 2 * (H : ℝ) ^ 55 ≤ c ^ 2 * (2 * M) ^ 55 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ 55 * (c ^ 2 * M ^ 55) := by ring
      _ ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by gcongr
  have h_lt_1015 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : c ^ 2 * (H : ℝ) ≤ 2 ^ 55 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 ≤ 2 ^ 55 * (H : ℝ) ^ 54 :=
      calc (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 = c ^ 2 * (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h_lt_921 : (B : ℝ) ≤ H := by exact_mod_cast h_le_3745.trans h_loc_3057
  have nor_101 : 0 < c ^ 2 := by positivity
  rw [div_lt_iff₀ nor_101] at hB
  nlinarith

end Corollaries_1
