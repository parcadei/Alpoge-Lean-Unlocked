module

public import P.IsIntegralOfPrimeLocalTests_M70436
public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone.ContinuousWeights
open Had_100

section Metric
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem smul_zero_1 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem matrix_norm_nonneg (x : X) : 0 ≤ isi_100 x := dist_nonneg

theorem prime_local_map_zero : isi_100 (0 : X) = 0 := dist_self _

theorem gauss_valuation_smul (a : ℝ≥0) (x : X) : isi_100 (a • x) = a * isi_100 x := by
  rw [isi_100, isi_100, ← dist_smul_smul_1, smul_zero_1]

theorem matrix_family_pairing_comm (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by rw [matrix_family_bilinear_form, matrix_family_bilinear_form, dist_comm, add_comm]

theorem pairing_self_eq_norm_sq (x : X) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := by simp [matrix_family_bilinear_form]

theorem bilinear_form_zero_right (x : X) : matrix_family_bilinear_form x 0 = 0 := by simp [matrix_family_bilinear_form, isi_100]

theorem bilinear_form_zero_left (x : X) : matrix_family_bilinear_form 0 x = 0 := by rw [matrix_family_pairing_comm, bilinear_form_zero_right]

theorem dist_sq_eq_symm_integral (x y : X) : dist x y ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form x y := by rw [matrix_family_bilinear_form]; ring

theorem eq_of_sq_le_of_pairing_le {x y : X} (h : isi_100 x ^ 2 + isi_100 y ^ 2 ≤ 2 * matrix_family_bilinear_form x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_sq_eq_symm_integral]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_smul_apply : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul_smul_1, ← measure_lower_bound]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem bilinear_form_smul_both (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) (a • y) = a ^ 2 * matrix_family_bilinear_form x y := by
  rw [matrix_family_bilinear_form, matrix_family_bilinear_form, gauss_valuation_smul, gauss_valuation_smul, dist_smul_smul_1]; ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem stable_subset_smul (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • exists_iterate_stable_prime_subset x y t = exists_iterate_stable_prime_subset (a • x) (a • y) t := by
  refine eq_segment_point_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul_smul_1, dist_smul_smul_1, dist_interpolate_1 x y ht]; ring
  · rw [dist_smul_smul_1, dist_smul_smul_1, dist_segment_right_1 x y ht]; ring

theorem interpolate_smul (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    exists_iterate_stable_prime_subset (a • x) (b • x) t = c • x := by
  refine (eq_segment_point_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [measure_lower_bound, measure_lower_bound, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [measure_lower_bound, measure_lower_bound, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem zero_iterate_eq_smul (x : X) {t : ℝ≥0} (ht : t ≤ 1) : exists_iterate_stable_prime_subset 0 x t = t • x := by
  have := interpolate_smul x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem mul_pairing_le_pairing_smul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (a • x) y := by
  have h := dist_sq_geodesic_le 0 x y (t := a) ⟨a.2, ha⟩
  rw [zero_iterate_eq_smul x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [matrix_family_bilinear_form, matrix_family_bilinear_form, gauss_valuation_smul]
  simp only [isi_100]
  linarith

theorem matrix_family_bilinear_form_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : matrix_family_bilinear_form (a • x) y = a * matrix_family_bilinear_form x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', bilinear_form_zero_left]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (mul_pairing_le_pairing_smul ha x y)
  have h := mul_pairing_le_pairing_smul ha y (a • x)
  rw [bilinear_form_smul_both, matrix_family_pairing_comm y, matrix_family_pairing_comm y] at h
  linarith

theorem bilinear_form_smul_left (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) y = a * matrix_family_bilinear_form x y := by
  rcases le_total a 1 with ha | ha
  · exact matrix_family_bilinear_form_smul_left_of_le_one ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := matrix_family_bilinear_form_smul_left_of_le_one (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem matrix_family_bilinear_form_smul_right (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form x (a • y) = a * matrix_family_bilinear_form x y := by
  rw [matrix_family_pairing_comm, bilinear_form_smul_left, matrix_family_pairing_comm]

theorem bilinear_form_smul_invariant (a b : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) (b • y) = a * b * matrix_family_bilinear_form x y := by
  rw [bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, mul_assoc]

theorem nonpos_of_nonneg_mul_le {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem pairing_measure_condition (z : X) : real_function_measure_condition (matrix_family_bilinear_form z) := fun x y t ht => by
  refine sub_nonpos.1 (nonpos_of_nonneg_mul_le (C := ((1 - t) * isi_100 x ^ 2 + t * isi_100 y ^ 2 - t * (1 - t) * dist x y ^ 2
    - isi_100 (exists_iterate_stable_prime_subset x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_sq_geodesic_le x y (T • z) ht
  simp only [dist_sq_eq_symm_integral (T • z), bilinear_form_smul_left] at h
  linarith

theorem squared_norm_interpolation_formula (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    isi_100 (exists_iterate_stable_prime_subset x y t) ^ 2 = (1 - t) ^ 2 * isi_100 x ^ 2 + t ^ 2 * isi_100 y ^ 2 + 2 * t * (1 - t) * matrix_family_bilinear_form x y := by
  have hxy := dist_sq_eq_symm_integral x y
  apply le_antisymm
  · have h := dist_sq_geodesic_le x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [isi_100] at h ⊢
    linarith
  · have h₁ := pairing_measure_condition x x y t ht
    have h₂ := dist_sq_eq_symm_integral x (exists_iterate_stable_prime_subset x y t)
    rw [dist_interpolate_1 x y ht, mul_pow, hxy] at h₂
    rw [pairing_self_eq_norm_sq] at h₁
    linarith

end Ari_102.MetricCone.ContinuousWeights
