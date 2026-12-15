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
  simpa [MetricCone.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem matrix_norm_nonneg (x : X) : 0 ≤ isi_100 x := dist_nonneg

theorem prime_local_map_zero : isi_100 (0 : X) = 0 := dist_self _

theorem gauss_valuation_smul (a : ℝ≥0) (x : X) : isi_100 (a • x) = a * isi_100 x := by
  simpa only [MetricCone.isi_100, Ari_102.MetricCone.ContinuousWeights.smul_zero_1] using MetricCone.dist_smul_smul_1 a x (0 : X)

theorem matrix_family_pairing_comm (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := by
  simp [MetricCone.matrix_family_bilinear_form, dist_comm, add_comm]

theorem pairing_self_eq_norm_sq (x : X) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := by
  simp [MetricCone.matrix_family_bilinear_form]

theorem bilinear_form_zero_right (x : X) : matrix_family_bilinear_form x 0 = 0 := by
  simp [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]

theorem bilinear_form_zero_left (x : X) : matrix_family_bilinear_form 0 x = 0 := by
  rw [matrix_family_pairing_comm, bilinear_form_zero_right]

theorem dist_sq_eq_symm_integral (x y : X) : dist x y ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form x y := by
  unfold MetricCone.matrix_family_bilinear_form
  ring

theorem eq_of_sq_le_of_pairing_le {x y : X} (h : isi_100 x ^ 2 + isi_100 y ^ 2 ≤ 2 * matrix_family_bilinear_form x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_symm_integral x y, dist_nonneg (x := x) (y := y)])

theorem continuous_smul_apply : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [MetricCone.dist_smul_smul_1, MetricCone.measure_lower_bound])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem bilinear_form_smul_both (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) (a • y) = a ^ 2 * matrix_family_bilinear_form x y := by
  unfold MetricCone.matrix_family_bilinear_form
  rw [gauss_valuation_smul, gauss_valuation_smul, MetricCone.dist_smul_smul_1]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem stable_subset_smul (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • exists_iterate_stable_prime_subset x y t = exists_iterate_stable_prime_subset (a • x) (a • y) t := by
  apply eq_segment_point_of_dist_le ht <;>
    simp [MetricCone.dist_smul_smul_1, dist_interpolate_1 x y ht, dist_segment_right_1 x y ht, mul_left_comm]

theorem interpolate_smul (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    exists_iterate_stable_prime_subset (a • x) (b • x) t = c • x := by
  symm
  apply eq_segment_point_of_dist_le ht <;> rw [MetricCone.measure_lower_bound, MetricCone.measure_lower_bound, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem zero_iterate_eq_smul (x : X) {t : ℝ≥0} (ht : t ≤ 1) : exists_iterate_stable_prime_subset 0 x t = t • x := by
  simpa [MetricCone.zero_smul'] using
    interpolate_smul x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem mul_pairing_le_pairing_smul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (a • x) y := by
  have uniform_point_valuation_bound := dist_sq_geodesic_le (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [zero_iterate_eq_smul x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at uniform_point_valuation_bound
  rw [MetricCone.matrix_family_bilinear_form, MetricCone.matrix_family_bilinear_form, gauss_valuation_smul]
  unfold MetricCone.isi_100
  nlinarith

theorem matrix_family_bilinear_form_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : matrix_family_bilinear_form (a • x) y = a * matrix_family_bilinear_form x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [MetricCone.zero_smul', bilinear_form_zero_left]
  have h := mul_pairing_le_pairing_smul ha y (a • x)
  rw [bilinear_form_smul_both, matrix_family_pairing_comm y, matrix_family_pairing_comm y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [mul_pairing_le_pairing_smul ha x y]

theorem bilinear_form_smul_left (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) y = a * matrix_family_bilinear_form x y := by
  rcases le_total a 1 with h | h
  · exact matrix_family_bilinear_form_smul_left_of_le_one h x y
  have e := matrix_family_bilinear_form_smul_left_of_le_one (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem matrix_family_bilinear_form_smul_right (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form x (a • y) = a * matrix_family_bilinear_form x y := by
  rw [matrix_family_pairing_comm, bilinear_form_smul_left, matrix_family_pairing_comm]

theorem bilinear_form_smul_invariant (a b : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) (b • y) = a * b * matrix_family_bilinear_form x y := by
  rw [bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, mul_assoc]

theorem nonpos_of_nonneg_mul_le {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem pairing_measure_condition (z : X) : real_function_measure_condition (matrix_family_bilinear_form z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * matrix_family_bilinear_form z x + t * matrix_family_bilinear_form z y - matrix_family_bilinear_form z (exists_iterate_stable_prime_subset x y t)) ≤
      ((1 - t) * isi_100 x ^ 2 + t * isi_100 y ^ 2 - t * (1 - t) * dist x y ^ 2
        - isi_100 (exists_iterate_stable_prime_subset x y t) ^ 2) / 2 := fun T => by
    have uniform_point_valuation_bound := dist_sq_geodesic_le x y (T • z) ht
    simp only [dist_sq_eq_symm_integral (T • z), bilinear_form_smul_left] at uniform_point_valuation_bound
    linarith
  linarith [nonpos_of_nonneg_mul_le key]

theorem squared_norm_interpolation_formula (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    isi_100 (exists_iterate_stable_prime_subset x y t) ^ 2 =
      (1 - t) ^ 2 * isi_100 x ^ 2 + t ^ 2 * isi_100 y ^ 2 + 2 * t * (1 - t) * matrix_family_bilinear_form x y := by
  have height_linear_forms_le := dist_sq_geodesic_le x y (0 : X) ht
  simp only [dist_comm (0 : X), ← MetricCone.isi_100.eq_1, dist_sq_eq_symm_integral x y] at height_linear_forms_le
  have hp := pairing_measure_condition (exists_iterate_stable_prime_subset x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (pairing_measure_condition x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (pairing_measure_condition y x y t ht) ht.1
  rw [pairing_self_eq_norm_sq] at hp hx hy
  rw [matrix_family_pairing_comm y x] at hy
  rw [matrix_family_pairing_comm (exists_iterate_stable_prime_subset x y t) x, matrix_family_pairing_comm (exists_iterate_stable_prime_subset x y t) y] at hp
  apply le_antisymm <;> nlinarith

end Ari_102.MetricCone.ContinuousWeights
