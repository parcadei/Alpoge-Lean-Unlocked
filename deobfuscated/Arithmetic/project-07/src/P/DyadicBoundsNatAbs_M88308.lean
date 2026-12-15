module
public import P.AffineRatioCoverPointCoordinates_M24388

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

namespace torus_measure_power_bound

def integer_log_cutoff (L : ℕ) (n : ℤ) : ℕ :=
  if n = 0 then 0 else if 0 < n then Nat.log 2 n.natAbs + 1 else Nat.log 2 n.natAbs + L + 2

def integer_set_condition (N : ℕ) (Q : Finset ℤ) : Prop :=
  Q ⊆ {0} ∨ ∃ j : ℕ, 2 ^ j ≤ N ∧ Q ⊆ Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))

theorem dyadic_bounds_nat_abs {n : ℤ} (hn : n ≠ 0) :
    2 ^ Nat.log 2 n.natAbs ≤ n.natAbs ∧ n.natAbs < 2 * 2 ^ Nat.log 2 n.natAbs := by
  have h0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.natAbs
  rw [pow_succ] at this
  omega

theorem dyadic_index_lt {N : ℕ} {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    integer_log_cutoff (Nat.log 2 N) n < 2 * Nat.log 2 N + 3 := by
  rw [Finset.mem_Icc] at hn
  have hle : Nat.log 2 n.natAbs ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  unfold integer_log_cutoff
  split_ifs <;> omega

theorem dyadic_condition_or_neg {N : ℕ} {Q : Finset ℤ} {k : ℕ} (hQ : Q ⊆ Finset.Icc (-(N : ℤ)) N)
    (hk : ∀ n ∈ Q, integer_log_cutoff (Nat.log 2 N) n = k) :
    integer_set_condition N Q ∨ integer_set_condition N (Q.image fun n => -n) := by
  rcases Q.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have exh_100 : ∀ n ∈ Q, Nat.log 2 n.natAbs ≤ Nat.log 2 N := fun n hn =>
    Nat.log_mono_right (by have := Finset.mem_Icc.1 (hQ hn); omega)
  have h_loc_6434 := Finset.mem_Icc.1 (hQ hx)
  by_cases hx0 : x = 0
  · refine Or.inl (Or.inl fun n hn => Finset.mem_singleton.2 ?_)
    have h1 := hk n hn
    have h2 := hk x hx
    unfold integer_log_cutoff at h1 h2
    split_ifs at h1 h2 <;> omega
  have hxb := dyadic_bounds_nat_abs hx0
  have h_le_4657 : 2 ^ Nat.log 2 x.natAbs ≤ N := by omega
  have hl := exh_100 x hx
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine Or.inr (Or.inr ⟨Nat.log 2 x.natAbs, h_le_4657, fun m hm => ?_⟩)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := exh_100 n hn
    have form_nonneg_of_mem : n < 0 ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold integer_log_cutoff at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := dyadic_bounds_nat_abs (by omega : n ≠ 0)
    rw [form_nonneg_of_mem.2] at hnb
    rw [Finset.mem_Icc]
    omega
  · refine Or.inl (Or.inr ⟨Nat.log 2 x.natAbs, h_le_4657, fun n hn => ?_⟩)
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := exh_100 n hn
    have form_nonneg_of_mem : 0 < n ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold integer_log_cutoff at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := dyadic_bounds_nat_abs (by omega : n ≠ 0)
    rw [form_nonneg_of_mem.2] at hnb
    rw [Finset.mem_Icc]
    omega

theorem one_le_bound_const {C : ℝ → ℝ} (hC : integer_pair_count_subpower_bound C) {ε : ℝ} (hε : 0 < ε) : 1 ≤ C ε := by
  have h := hC ε hε 1 le_rfl 4 4
  norm_num at h
  have hpos : 1 ≤ integer_pair_count (Finset.Icc (1 : ℤ) 2) 4 4 := by
    unfold integer_pair_count
    exact Finset.card_pos.2 ⟨fun _ => 1, by simp [Fin.sum_univ_four]⟩
  exact le_trans (by exact_mod_cast hpos) h

theorem count_le_nonneg_constant_mul_rpow {C : ℝ → ℝ} (hC : integer_pair_count_subpower_bound C) (hM : finite_measure_condition_21) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) {Q : Finset ℤ} (hQ : integer_set_condition N Q) (s c : ℤ) :
    (integer_pair_count Q s c : ℝ) ≤ max (C ε) 0 * (N : ℝ) ^ ε := by
  rcases hQ with h | ⟨j, hj, h⟩
  · have h1 : integer_pair_count Q s c ≤ 1 := by
      refine (hM _ _ s c h).trans ?_
      unfold integer_pair_count
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hN1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    calc (integer_pair_count Q s c : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le ((one_le_bound_const hC hε).trans (le_max_left _ _)) hN1
  · calc (integer_pair_count Q s c : ℝ) ≤ integer_pair_count (Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))) s c := by
          exact_mod_cast hM _ _ s c h
      _ ≤ C ε * ((2 ^ j : ℕ) : ℝ) ^ ε := hC ε hε _ Nat.one_le_two_pow s c
      _ ≤ max (C ε) 0 * ((2 ^ j : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hε.le)
          (le_max_right _ _)

theorem integral_norm_pow_eight_le {Q : Finset ℤ} {R : ℝ} (hE : fourier_measure_bound) (hR : fourier_cardinality_bound)
    (h : (∀ s c, (integer_pair_count Q s c : ℝ) ≤ R) ∨ ∀ s c, (integer_pair_count (Q.image fun n => -n) s c : ℝ) ≤ R)
    (a : ℤ → ℂ) : ∫ t, ‖torus_exp_sum Q a t‖ ^ 8 ≤ R * fourier_energy Q a ^ 4 := by
  rcases h with h | h
  · exact hE Q a R h
  have hQ : (Q.image fun n : ℤ => -n).image (fun n => -n) = Q := by
    rw [Finset.image_image]
    simp
  have h_loc_18941 : fourier_energy (Q.image fun n : ℤ => -n) (fun n => a (-n)) = fourier_energy Q a := by
    unfold fourier_energy
    rw [Finset.sum_image fun x _ y _ hxy => neg_inj.1 hxy]
    simp
  calc ∫ t, ‖torus_exp_sum Q a t‖ ^ 8
      = ∫ t, ‖torus_exp_sum ((Q.image fun n : ℤ => -n).image fun n => -n) a t‖ ^ 8 := by rw [hQ]
    _ = ∫ t, ‖torus_exp_sum (Q.image fun n : ℤ => -n) (fun n => a (-n)) t‖ ^ 8 := hR _ a
    _ ≤ R * fourier_energy (Q.image fun n : ℤ => -n) (fun n => a (-n)) ^ 4 := hE _ _ R h
    _ = R * fourier_energy Q a ^ 4 := by rw [h_loc_18941]

theorem sum_fourth_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 4 ≤ (∑ i ∈ s, f i) ^ 4 := by
  calc ∑ i ∈ s, f i ^ 4 ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ 3 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := Finset.single_le_sum hf hi
        have h2 := hf i hi
        calc f i ^ 4 = f i * f i ^ 3 := by ring
          _ ≤ f i * (∑ j ∈ s, f j) ^ 3 := by gcongr
    _ = (∑ i ∈ s, f i) ^ 4 := by rw [← Finset.sum_mul]; ring

end torus_measure_power_bound

open torus_measure_power_bound in
theorem torus_measure_power_of_cardinality (hE : fourier_measure_bound) (hS : bounded_arithmetic_data) (hR : fourier_cardinality_bound) (hM : finite_measure_condition_21)
    (hL : torus_cardinality_bound) : torus_measure_power_bound := by
  intro C hC ε hε N hN a
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, h_loc_18331⟩ : ∃ R, R = max (C (ε / 2)) 0 * (N : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have hlo_118 : 0 ≤ R := h_loc_18331 ▸ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let P : Fin (2 * Nat.log 2 N + 3) → Finset ℤ := fun k =>
    (Finset.Icc (-(N : ℤ)) N).filter fun n => integer_log_cutoff (Nat.log 2 N) n = k
  have hsplit := hS (2 * Nat.log 2 N + 3) (Finset.Icc (-(N : ℤ)) N) P a
    (fun j k hjk => Finset.disjoint_filter.2 fun n _ h1 h2 => hjk (Fin.ext (h1.symm.trans h2)))
    (fun k => Finset.filter_subset _ _)
    (fun n hn => ⟨⟨integer_log_cutoff (Nat.log 2 N) n, dyadic_index_lt hn⟩, Finset.mem_filter.2 ⟨hn, rfl⟩⟩)
  have h_loc_3813 : ∀ k, ∫ t, ‖torus_exp_sum (P k) a t‖ ^ 8 ≤ R * fourier_energy (P k) a ^ 4 := by
    intro k
    refine integral_norm_pow_eight_le hE hR ?_ a
    rw [h_loc_18331]
    rcases dyadic_condition_or_neg (Q := P k) (k := k) (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.1 hn).2) with h | h
    · exact Or.inl (count_le_nonneg_constant_mul_rpow hC hM hε2 hN h)
    · exact Or.inr (count_le_nonneg_constant_mul_rpow hC hM hε2 hN h)
  have h_loc_18941 : ∑ k, fourier_energy (P k) a = fourier_energy (Finset.Icc (-(N : ℤ)) N) a :=
    (Fin.sum_univ_eq_sum_range (fun k => ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter
      (fun n => integer_log_cutoff (Nat.log 2 N) n = k), ‖a n‖ ^ 2) _).trans
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_range.2 (dyadic_index_lt hn)) _)
  have h_loc_2432 : ∑ k, fourier_energy (P k) a ^ 4 ≤ fourier_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
    rw [← h_loc_18941]
    exact sum_fourth_pow_le_pow_sum _ _ fun k _ => Finset.sum_nonneg fun n _ => by positivity
  have exh_100 := hL (ε / 2) hε2 N hN
  have hconst : 14 / (ε / 2 * Real.log 2) = 28 / (ε * Real.log 2) := by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hconst] at exh_100
  have hNe : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hN : (0 : ℝ) < N), add_halves]
  calc ∫ t, ‖torus_exp_sum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8
      ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, ∫ t, ‖torus_exp_sum (P k) a t‖ ^ 8 := hsplit
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, R * fourier_energy (P k) a ^ 4 := by
        gcongr with k
        exact h_loc_3813 k
    _ = ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * ∑ k, fourier_energy (P k) a ^ 4) := by
        simp only [Finset.mul_sum]
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * fourier_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_2432 hlo_118) (by positivity)
    _ ≤ (28 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ (ε / 2) * (R * fourier_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_right exh_100 (mul_nonneg hlo_118 (by positivity))
    _ = (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0 * (N : ℝ) ^ ε *
          fourier_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
        rw [hNe, h_loc_18331]
        ring

end w_arith.PolynomialMeasure_10.PrimeAverages_1
