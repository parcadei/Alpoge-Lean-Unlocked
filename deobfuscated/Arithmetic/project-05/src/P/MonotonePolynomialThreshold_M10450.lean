module
public import P.BinaryFormPowerLeRadicalMul_M99394
public import P.ManySmallFactorsOfProdLe_M52053
public import P.EventuallyCombinatorialBoundSqLtCube_M81852
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Polynomial

def polynomial_cutoff_1 (c : ℕ) : ℕ := max (2 ^ 100) (2 ^ 55 * c ^ 2 + 1)

theorem monotone_polynomial_threshold : Monotone polynomial_cutoff_1 := fun _ _ hab =>
  max_le_max le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)) 1)

theorem primrec_polynomial_threshold_1 : Primrec polynomial_cutoff_1 :=
  (Primrec.nat_max.comp (Primrec.const (2 ^ 100))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 ^ 55)) (Primrec.nat_mul.comp Primrec.id Primrec.id))
      (Primrec.const 1))).of_eq fun c => by simp [polynomial_cutoff_1, sq]

private lemma radical_one_le_one_1 : naturalRadical_1 1 ≤ 1 := by
  simp [naturalRadical_1]

private lemma radical_mul_le (x y : ℕ) : naturalRadical_1 (x * y) ≤ naturalRadical_1 x * naturalRadical_1 y := by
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

theorem combinatorial_bound_sq_lt_cube {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) {n d k y l : ℕ}
    (h : admissible_counting_parameters n d k y l) (hk : polynomial_cutoff_1 (K 30 (600 ^ 30) 1) ≤ k) :
    combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3 := by
  set C := K 30 (600 ^ 30) 1 with hC
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_le_2489 : 2 ^ 100 ≤ k := le_of_max_le_left hk
  have h_le_3745 : 2 ^ 55 * C ^ 2 + 1 ≤ k := le_of_max_le_right hk
  have val_151 : 1 ≤ k := le_trans (Nat.one_le_two_pow) h_le_2489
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
  have hlo_168 := many_small_factors_of_prod_le h_le_2489 (Finset.Ico a k) r hcard (fun i _ => h_loc_24420 i) height_bound_prod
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
  have hei_109 := binary_form_power_le_radical_mul hK 600 1 h_ne_zero_245 h_lt_107 hcop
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
    Finset.le_prod_of_submultiplicative naturalRadical_1 radical_one_le_one_1 radical_mul_le T _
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
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((30 : ℕ) : ℝ) - 2 - 1 / (((1 : ℕ) : ℝ) + 1) = (55 / 2 : ℝ) := by norm_num
  rw [hscard, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_mem_1146, ← hC] at hei_109
  set M := max (a' : ℝ) (d : ℝ) with hM
  have first_period_eq : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul first_period_eq]
    norm_num
  have h_loc_15205 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_loc_1282
  have h1 : M ^ 55 ≤ (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ M ^ (55 / 2 : ℝ) := Real.rpow_nonneg first_period_eq _
    have := pow_le_pow_left₀ hlhs (hei_109.trans (mul_le_mul_of_nonneg_left h_loc_15205 (Nat.cast_nonneg _))) 2
    calc M ^ 55 = (M ^ (55 / 2 : ℝ)) ^ 2 := hsq.symm
      _ ≤ ((C : ℝ) * (H : ℝ) ^ 27) ^ 2 := this
      _ = (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by ring
  have h_loc_13632 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_arg_11003, combinatorial_bound, ha']
    nlinarith
  have h_loc_19845 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_loc_13632
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : (H : ℝ) ^ 55 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_loc_19845 55
    calc (H : ℝ) ^ 55 ≤ (2 * M) ^ 55 := this
      _ = 2 ^ 55 * M ^ 55 := by ring
      _ ≤ 2 ^ 55 * ((C : ℝ) ^ 2 * (H : ℝ) ^ 54) := by gcongr
      _ = (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by ring
  have h_lt_1015 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : (H : ℝ) ≤ 2 ^ 55 * (C : ℝ) ^ 2 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (H : ℝ) * (H : ℝ) ^ 54 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 :=
      calc (H : ℝ) * (H : ℝ) ^ 54 = (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h4 : H ≤ 2 ^ 55 * C ^ 2 := by exact_mod_cast h3
  omega

end Corollaries_1
