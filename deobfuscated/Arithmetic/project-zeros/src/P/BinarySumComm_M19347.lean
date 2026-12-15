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

private lemma add_eq_two_smul_midpoint (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • exists_iterate_stable_prime_subset x y (1 / 2) := rfl

theorem binary_sum_comm (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (mid_comm x y)

theorem pairing_box_add_of_opposite (z x y : X) : matrix_family_bilinear_form z x + matrix_family_bilinear_form z y ≤ matrix_family_bilinear_form z (x ⊞₂ y) := by
  have := pairing_measure_condition z x y (1 / 2) half_characteristic_mem_level
  rw [add_eq_two_smul_midpoint, matrix_family_bilinear_form_smul_right]; push_cast; linarith

theorem norm_add_sq_1 (x y : X) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 + 2 * matrix_family_bilinear_form x y := by
  rw [add_eq_two_smul_midpoint, gauss_valuation_smul, mul_pow, squared_norm_interpolation_formula x y half_characteristic_mem_level]; push_cast; ring

theorem dist_translate_scaled_sum (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_geodesic_le x y x' y' half_characteristic_mem_level
  rw [add_eq_two_smul_midpoint, add_eq_two_smul_midpoint, MetricCone.dist_smul_smul_1]; push_cast; linarith

theorem pairing_add_self (x y : X) : matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  have e := dist_sq_eq_symm_integral x (exists_iterate_stable_prime_subset x y (1 / 2))
  rw [dist_interpolate_1 x y half_characteristic_mem_level] at e
  rw [add_eq_two_smul_midpoint, matrix_family_bilinear_form_smul_right]; push_cast
  linarith [squared_norm_interpolation_formula x y half_characteristic_mem_level, dist_sq_eq_symm_integral x y]

theorem dist_add_right_1 (x y : X) : dist x (x ⊞₂ y) = isi_100 y := by
  have e := dist_sq_eq_symm_integral x (x ⊞₂ y)
  rw [norm_add_sq_1, pairing_add_self] at e
  exact (sq_eq_sq₀ dist_nonneg (matrix_norm_nonneg y)).1 (by linarith)

theorem pairing_mixed_sub_le (x x' y y' : X) :
    matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y - matrix_family_bilinear_form x y' + matrix_family_bilinear_form x' y' ≤ dist x x' * dist y y' := by
  linarith [Had_100.exists_hermitian_quadratic_potential x x' y y', dist_sq_eq_symm_integral x y, dist_sq_eq_symm_integral x' y, dist_sq_eq_symm_integral x y',
    dist_sq_eq_symm_integral x' y']

theorem continuous_pair_add : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [dist_translate_scaled_sum p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem eq_sum_of_pairing_inequality {w x y : X} (h : isi_100 w ^ 2 ≤ isi_100 (x ⊞₂ y) ^ 2)
    (h' : isi_100 (x ⊞₂ y) ^ 2 ≤ matrix_family_bilinear_form w x + matrix_family_bilinear_form w y) :
    w = x ⊞₂ y :=
  eq_of_sq_le_of_pairing_le (by linarith [pairing_box_add_of_opposite w x y])

theorem add_of_eventual_residue_model {w x y : X} (h : isi_100 w ≤ isi_100 (x ⊞₂ y))
    (h' : isi_100 (x ⊞₂ y) ^ 2 ≤ matrix_family_bilinear_form w x + matrix_family_bilinear_form w y) : w = x ⊞₂ y :=
  eq_sum_of_pairing_inequality (pow_le_pow_left₀ (matrix_norm_nonneg w) h 2) h'

theorem smul_metric_cone_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [add_eq_two_smul_midpoint, add_eq_two_smul_midpoint, ← ContinuousWeights.stable_subset_smul a x y half_characteristic_mem_level, smul_smul, smul_smul, mul_comm]

theorem smul_add_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := interpolate_smul x (a := a) (b := b) (c := (a + b) / 2) half_characteristic_mem_level (by push_cast; ring)
  rw [add_eq_two_smul_midpoint, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem box_zero_eq_top (x : X) : x ⊞₂ 0 = x := by
  have := smul_add_smul_same (1 : ℝ≥0) 0 x
  rwa [one_smul, MetricCone.zero_smul', add_zero, one_smul] at this

theorem geodesic_eq_weighted_pair (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exists_iterate_stable_prime_subset x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := pairing_box_add_of_opposite x (a • x) (b • y)
  have hy := pairing_box_add_of_opposite y (a • x) (b • y)
  have hp := norm_add_sq_1 (a • x) (b • y)
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, ha, hb] at hx
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm y x, ha, hb] at hy
  rw [gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_invariant, ha, hb] at hp
  apply eq_of_sq_le_of_pairing_le
  rw [squared_norm_interpolation_formula x y ht, hp, matrix_family_pairing_comm (exists_iterate_stable_prime_subset x y t)]
  have hg := pairing_measure_condition (a • x ⊞₂ b • y) x y t ht
  rw [matrix_family_pairing_comm _ x, matrix_family_pairing_comm _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem bilinear_form_add_smul_right (V x : X) (s : ℝ≥0) : matrix_family_bilinear_form V (x ⊞₂ s • V) = matrix_family_bilinear_form V x + s * isi_100 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [MetricCone.zero_smul', box_zero_eq_top]
  have h := pairing_add_self (s • V) x
  rw [binary_sum_comm (s • V) x, bilinear_form_smul_left, bilinear_form_smul_left, gauss_valuation_smul] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem add_smul_same_direction (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := pairing_box_add_of_opposite x (x ⊞₂ s • V) (r • V)
  rw [pairing_add_self, matrix_family_pairing_comm x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply eq_sum_of_pairing_inequality <;>
    simp only [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ V, bilinear_form_add_smul_right] at h ⊢ <;>
    push_cast <;> linarith

theorem antitone_dist_parallel_rays (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← add_smul_same_direction, ← add_smul_same_direction]
  simpa using dist_translate_scaled_sum (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem sum_pairing_le_pairing_sum (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, matrix_family_bilinear_form z (x i) ≤ matrix_family_bilinear_form z (large_parameter_bound_add x n) := by
  induction n with
  | zero => simp [MetricCone.large_parameter_bound_add, bilinear_form_zero_right]
  | succ n ih =>
    rw [Finset.sum_range_succ, MetricCone.large_parameter_bound_add]
    linarith [pairing_box_add_of_opposite z (large_parameter_bound_add x n) (x n)]

theorem inductive_mean_eq_scaled_sum (x : ℕ → X) (n : ℕ) :
    inductive_mean x n = ((n : ℝ≥0) + 1)⁻¹ • large_parameter_bound_add x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [binary_sum_comm, box_zero_eq_top]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [Had_100.inductive_mean, ih, geodesic_eq_weighted_pair _ _ hτ, smul_smul, e1, e2, ← smul_metric_cone_box]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem cone_add_assoc_1 (h : AdditivePairingCone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, matrix_family_bilinear_form c (x ⊞₂ y ⊞₂ z) = matrix_family_bilinear_form c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [pairing_self_eq_norm_sq] at h1
  rw [pairing_self_eq_norm_sq, matrix_family_pairing_comm] at h2
  exact eq_of_sq_le_of_pairing_le (by linarith)

end Flat

end Ari_102.MetricCone.ContinuousWeights
