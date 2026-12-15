module

public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone.ContinuousWeights
open Had_100

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem half_characteristic_mem_level : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem binary_sum_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_comm]

theorem pairing_box_add_of_opposite (z x y : X) : matrix_family_bilinear_form z x + matrix_family_bilinear_form z y ≤ matrix_family_bilinear_form z (x ⊞₂ y) := by
  have h := pairing_measure_condition z x y _ half_characteristic_mem_level
  rw [box, matrix_family_bilinear_form_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem norm_add_sq_1 (x y : X) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 + 2 * matrix_family_bilinear_form x y := by
  rw [box, gauss_valuation_smul, mul_pow, mid, squared_norm_interpolation_formula x y half_characteristic_mem_level, NNReal.coe_ofNat]; ring

theorem dist_translate_scaled_sum (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodesic_le x y x' y' half_characteristic_mem_level
  rw [box, box, dist_smul_smul_1, mid, mid, NNReal.coe_ofNat]
  linarith

theorem pairing_add_self (x y : X) : matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  have h := dist_sq_eq_symm_integral x (exists_iterate_stable_prime_subset x y (1 / 2))
  rw [dist_interpolate_1 x y half_characteristic_mem_level, mul_pow, dist_sq_eq_symm_integral x y, squared_norm_interpolation_formula x y half_characteristic_mem_level] at h
  rw [box, matrix_family_bilinear_form_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem dist_add_right_1 (x y : X) : dist x (x ⊞₂ y) = isi_100 y := by
  rw [← pow_left_inj₀ dist_nonneg (matrix_norm_nonneg y) two_ne_zero, dist_sq_eq_symm_integral, pairing_add_self, norm_add_sq_1]; ring

theorem pairing_mixed_sub_le (x x' y y' : X) : matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y - matrix_family_bilinear_form x y' + matrix_family_bilinear_form x' y' ≤ dist x x' * dist y y' := by
  have h := exists_hermitian_quadratic_potential x x' y y'
  simp only [dist_sq_eq_symm_integral] at h
  linarith

theorem continuous_pair_add : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_translate_scaled_sum _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem add_of_eventual_residue_model {w x y : X} (h : isi_100 w ≤ isi_100 (x ⊞₂ y)) (h' : isi_100 (x ⊞₂ y) ^ 2 ≤ matrix_family_bilinear_form w x + matrix_family_bilinear_form w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (matrix_norm_nonneg w) h 2
  have h₂ := pairing_box_add_of_opposite w x y
  exact eq_of_sq_le_of_pairing_le (by linarith)

theorem eq_sum_of_pairing_inequality {w x y : X} (h : isi_100 w ^ 2 ≤ isi_100 (x ⊞₂ y) ^ 2) (h' : isi_100 (x ⊞₂ y) ^ 2 ≤ matrix_family_bilinear_form w x + matrix_family_bilinear_form w y) :
    w = x ⊞₂ y := add_of_eventual_residue_model (le_of_sq_le_sq h (matrix_norm_nonneg _)) h'

theorem smul_metric_cone_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← stable_subset_smul a x y half_characteristic_mem_level, ← mul_smul, ← mul_smul, mul_comm]

theorem smul_add_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, interpolate_smul x (c := (a + b) / 2) half_characteristic_mem_level (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem box_zero_eq_top (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using smul_add_smul_same 1 0 x

theorem geodesic_eq_weighted_pair (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exists_iterate_stable_prime_subset x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : isi_100 ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * isi_100 x ^ 2 + t ^ 2 * isi_100 y ^ 2 + 2 * t * (1 - t) * matrix_family_bilinear_form x y := by
    rw [norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_invariant, h₁, h₂]; ring
  refine eq_sum_of_pairing_inequality (by rw [hn, squared_norm_interpolation_formula x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (pairing_measure_condition x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (pairing_measure_condition y x y t ht) ht.1
  rw [pairing_self_eq_norm_sq] at hx hy
  rw [matrix_family_pairing_comm y x] at hy
  rw [hn, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h₁, h₂, matrix_family_pairing_comm (exists_iterate_stable_prime_subset x y t) x, matrix_family_pairing_comm (exists_iterate_stable_prime_subset x y t) y]
  linarith

theorem bilinear_form_add_smul_right (V x : X) (s : ℝ≥0) : matrix_family_bilinear_form V (x ⊞₂ s • V) = matrix_family_bilinear_form V x + s * isi_100 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', box_zero_eq_top]
  have h := pairing_add_self (s • V) x
  rw [binary_sum_comm, bilinear_form_smul_left, bilinear_form_smul_left, gauss_valuation_smul] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem add_smul_same_direction (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : isi_100 (x ⊞₂ (s + r) • V) ^ 2 = isi_100 x ^ 2 + (s + r) ^ 2 * isi_100 V ^ 2 + 2 * (s + r) * matrix_family_bilinear_form V x := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x, NNReal.coe_add]; ring
  refine eq_sum_of_pairing_inequality (le_of_eq ?_) ?_
  · rw [hn, norm_add_sq_1, norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ V, matrix_family_pairing_comm _ V,
      bilinear_form_add_smul_right]
    ring
  · have hx := pairing_box_add_of_opposite x (x ⊞₂ s • V) (r • V)
    rw [pairing_add_self, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x V] at hx
    rw [hn, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (_ ⊞₂ _) x, matrix_family_pairing_comm (_ ⊞₂ _) V, bilinear_form_add_smul_right, bilinear_form_add_smul_right, NNReal.coe_add]
    linarith

theorem antitone_dist_parallel_rays (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [add_smul_same_direction, dist_self, add_zero] using dist_translate_scaled_sum (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_pairing_le_pairing_sum (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, matrix_family_bilinear_form z (x i) ≤ matrix_family_bilinear_form z (large_parameter_bound_add x n) := by
  induction n with
  | zero => simp [large_parameter_bound_add, bilinear_form_zero_right]
  | succ n ih =>
    rw [Finset.sum_range_succ, large_parameter_bound_add]
    exact (add_le_add_left ih _).trans (pairing_box_add_of_opposite _ _ _)

theorem inductive_mean_eq_scaled_sum (x : ℕ → X) (n : ℕ) : inductive_mean x n = ((n : ℝ≥0) + 1)⁻¹ • large_parameter_bound_add x (n + 1) := by
  induction n with
  | zero => simp [inductive_mean, large_parameter_bound_add, binary_sum_comm (0 : X), box_zero_eq_top]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [inductive_mean, geodesic_eq_weighted_pair _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_metric_cone_box, large_parameter_bound_add.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem cone_add_assoc_1 (h : AdditivePairingCone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : isi_100 (x ⊞₂ y ⊞₂ z) ^ 2 = isi_100 (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, matrix_family_pairing_comm _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      matrix_family_pairing_comm z x, matrix_family_pairing_comm z y]
    ring
  refine eq_sum_of_pairing_inequality hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, pairing_self_eq_norm_sq]

end Flat

end Ari_102.MetricCone.ContinuousWeights
