module

public import P.ExistsFiniteRationalRepresentatives_M90396
public import P.FamilyCoordinateLeRank_M49100
public import P.RootCertificateAffineRelations_M94009
public import P.MeasureErrorMono_M72927

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate ExtendedRiemannHypothesis_1.FiniteNormSum

open Classical

theorem integer_scale_index_le (η β : ℝ) (r h₀ : ℕ) (t : Fin (exists_finite_rational_representatives β r h₀)) (k : ℤ) : integer_scale_index η β r h₀ t k ≤ r :=
  dyadic_coordinate_index_le η β r h₀ _ k

theorem interval_index_of_dyadic_ne_zero {η β : ℝ} {r h₀ : ℕ} {x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : dyadic_coordinate_index η β r h₀ x k ≠ 0) : interval_index_condition 1 η β k := by
  by_contra hI
  apply hk
  unfold dyadic_coordinate_index
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [projections_preserve_neg_eigenspace, hI]

private lemma log_ratio_le_three_mul {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem integer_scale_approximation_data {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    NumberFieldApproximationData η (integer_scale_index η β r h₀) := by
  intro t k eva_108
  obtain ⟨hk, -, he, -⟩ := exponential_index_window_bounds one_pos hη (by linarith) (interval_index_of_dyadic_ne_zero (x := representative_index_equiv β r h₀ t) eva_108)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem shifted_index_bounds_of_nonzero {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (exists_finite_rational_representatives β r h₀)) (k : ℤ) (hk : integer_scale_index η β r h₀ t k ≠ 0) :
    0 ≤ k - logarithmic_offset η β ∧ (k - logarithmic_offset η β + 1) * η ≤ β₀ := by
  have hI := interval_index_of_dyadic_ne_zero (x := representative_index_equiv β r h₀ t) hk
  simp only [interval_index_condition, scale_by_seven_fifths, is_term_mul, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have h_le_7928 : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have val_151 : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have matrix_comparison_of_local_data : Real.log (7 / 5 * (1 - β)) ≤ logarithmic_offset η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : logarithmic_offset η β ≤ k := by
    unfold logarithmic_offset
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 h_le_7928)
  have exh_100 := log_ratio_le_three_mul hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem log_scale_nonneg {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ logarithmic_offset η β := by
  unfold logarithmic_offset
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem abs_log_index_mul_mesh_le {η β : ℝ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(logarithmic_offset η β : ℝ) * η| ≤ 1 := by
  have h0 := log_scale_nonneg hη hβ'
  have h_loc_23187 : (0 : ℝ) ≤ logarithmic_offset η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (logarithmic_offset η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma floor_add_one_le_card_filter (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma integer_interval_of_derivative_bound {η β : ℝ} {r h₀ : ℕ} (hN : FiniteScaleParameters 1 η β r 0) (x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * coordinates_of_weight_operator β r / 20) (wed_100 : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (dyadic_coordinate_index η β r h₀ x k : ℝ) := by
  have hβ := hN.beta_condition
  have hβ' := hN.beta_le_one_twentieth
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ dyadic_coordinate_index η β r h₀ x k := by
    unfold dyadic_coordinate_index
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have h_loc_24643 : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have has_independent_restrictions := finite_scale_gap_lower_bound (k := k) (l := (x.1 : ℕ)) (ν := ν) hN h_loc_24643 hl
      (by unfold scale_by_seven_fifths; linarith) (by unfold is_term_mul scale_by_seven_fifths; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (dyadic_coordinate_index η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma integer_scale_sum_lower_bound {η β : ℝ} {r h₀ : ℕ} (hN : FiniteScaleParameters 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (integer_scale_index η β r h₀ t k : ℝ)) / exists_finite_rational_representatives β r h₀ := by
  have hβ := hN.beta_condition
  have hβ' := hN.beta_le_one_twentieth
  have hsum : ∑ t, (integer_scale_index η β r h₀ t k : ℝ) = ∑ x, (dyadic_coordinate_index η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (representative_index_equiv β r h₀) (fun x => (dyadic_coordinate_index η β r h₀ x k : ℝ))
  rw [hsum]
  set n := coordinates_of_weight_operator β r with hn
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have h_loc_24499 := floor_add_one_le_card_filter (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have h_loc_13642 := floor_add_one_le_card_filter (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at h_loc_24499
  rw [← hB] at h_loc_13642
  push_cast at h_loc_24499 h_loc_13642
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have h_loc_13002 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (dyadic_coordinate_index η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact integer_interval_of_derivative_bound hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (dyadic_coordinate_index η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (dyadic_coordinate_index η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (dyadic_coordinate_index η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (exists_finite_rational_representatives β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [exists_finite_rational_representatives]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem sum_logarithmic_window_bound : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (logarithmic_offset η (logarithmic_threshold_1 β₀)) (logarithmic_offset η (logarithmic_threshold_1 β₀) + ⌈β₀ / η⌉),
      (∑ t, (integer_scale_index η (logarithmic_threshold_1 β₀) r h₀ t k : ℝ)) / exists_finite_rational_representatives (logarithmic_threshold_1 β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη complex_coordinates hr hh
  have hb1 : β₀ / 5 ≤ logarithmic_threshold_1 β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * logarithmic_threshold_1 β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold logarithmic_threshold_1
    linarith
  have h_mem_2364 : logarithmic_threshold_1 β₀ ≤ 1 / 500 := min_le_right _ _
  set β := logarithmic_threshold_1 β₀ with h_arg_7427
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have h_le_2958 : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : FiniteScaleParameters 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, h_le_2958, hr1, le_rfl⟩
  have h_loc_110 : 2 ≤ β * 2 ^ h₀ / 70 := by
    have abv_100 : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have h_le_8727 : x ≤ 1 / 10000 := by linarith
  set NondegenerateAdjointRepresentation := Real.log (7 / 5 * (1 - x)) with h_le_3234
  set ArithmeticCompatibility := Real.log (7 / 5 * (1 + x)) with h_ne_zero_1086
  set h_loc_19327 := Real.log (7 / 5 * (1 - β)) with h_lt_325
  set shifted_commutator_sandwich_eq_zero : ℤ := ⌈NondegenerateAdjointRepresentation / η⌉ with val_151
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set com_109 := logarithmic_offset η β with matrix_comparison_of_local_data
  have h_loc_9177 : NondegenerateAdjointRepresentation + 3 * β / 40 ≤ ArithmeticCompatibility := by
    rw [h_le_3234, h_ne_zero_1086, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have spe_100 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_le_6783 : NondegenerateAdjointRepresentation ≤ h_loc_19327 + 2 * β := by
    rw [h_le_3234, h_lt_325, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have spe_100 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_le_1275 : NondegenerateAdjointRepresentation ≤ shifted_commutator_sandwich_eq_zero * η := by
    have := Int.le_ceil (NondegenerateAdjointRepresentation / η)
    rwa [div_le_iff₀ hη] at this
  have h_loc_1453 : (shifted_commutator_sandwich_eq_zero : ℝ) * η < NondegenerateAdjointRepresentation + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (NondegenerateAdjointRepresentation / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_le_7746 : h_loc_19327 ≤ com_109 * η := by
    have := Int.le_ceil (h_loc_19327 / η)
    rwa [div_le_iff₀ hη] at this
  have h_loc_293 : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have h_le_3149 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have h_le_5909 : com_109 ≤ shifted_commutator_sandwich_eq_zero := by
    rw [matrix_comparison_of_local_data, val_151]
    unfold logarithmic_offset
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have product_index_transfer : shifted_commutator_sandwich_eq_zero + m ≤ com_109 + ⌈β₀ / η⌉ := by
    have twisted_real_part_cosine_bound : ((shifted_commutator_sandwich_eq_zero + m - com_109 : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := twisted_real_part_cosine_bound.trans (Int.le_ceil (β₀ / η))
    have : shifted_commutator_sandwich_eq_zero + m - com_109 ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico shifted_commutator_sandwich_eq_zero (shifted_commutator_sandwich_eq_zero + m) ⊆ Finset.Ico com_109 (com_109 + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico h_le_5909 product_index_transfer
  have hT : ∀ k ∈ Finset.Ico shifted_commutator_sandwich_eq_zero (shifted_commutator_sandwich_eq_zero + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (integer_scale_index η β r h₀ t k : ℝ)) / exists_finite_rational_representatives β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h_le_3296 : (shifted_commutator_sandwich_eq_zero : ℝ) ≤ k := by exact_mod_cast hk.1
    have h_loc_9983 : (k : ℝ) + 1 ≤ shifted_commutator_sandwich_eq_zero + m := by
      have : k + 1 ≤ shifted_commutator_sandwich_eq_zero + m := hk.2
      exact_mod_cast this
    refine integer_scale_sum_lower_bound hN h_loc_110 ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_le_3296 hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_loc_9983 hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show shifted_commutator_sandwich_eq_zero + (m : ℤ) - shifted_commutator_sandwich_eq_zero = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (integer_scale_index η β r h₀ t k : ℝ)) / exists_finite_rational_representatives β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_14099 := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem logarithmic_threshold_bounds {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ logarithmic_threshold_1 β₀ ∧ 3 * logarithmic_threshold_1 β₀ ≤ β₀ ∧ logarithmic_threshold_1 β₀ ≤ 1 / 500 := by
  unfold logarithmic_threshold_1
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness
