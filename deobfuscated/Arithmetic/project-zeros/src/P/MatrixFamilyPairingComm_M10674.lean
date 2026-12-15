module

public import P.IsIntegralOfPrimeLocalTests_M70436
public import P.InductiveMeanPairMem_M29940
import P.ProjectionPairingBounds_M07101

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]
section Metric
omit [Had_100 X]
theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  MetricCone.dist_smul_smul_1 a x y
@[simp] theorem nnreal_zero_smul (x : X) : (0 : ℝ≥0) • x = 0 := MetricCone.zero_smul' x
@[simp] theorem smul_zero_1 (a : ℝ≥0) : a • (0 : X) = 0 := ContinuousWeights.smul_zero_1 a
theorem matrix_norm_nonneg (x : X) : 0 ≤ isi_100 x := ContinuousWeights.matrix_norm_nonneg x
@[simp] theorem prime_local_map_zero : isi_100 (0 : X) = 0 := ContinuousWeights.prime_local_map_zero
theorem gauge_eq_zero_iff {x : X} : isi_100 x = 0 ↔ x = 0 := dist_eq_zero
theorem gauss_valuation_smul (a : ℝ≥0) (x : X) : isi_100 (a • x) = a * isi_100 x := ContinuousWeights.gauss_valuation_smul a x
theorem matrix_family_pairing_comm (x y : X) : matrix_family_bilinear_form x y = matrix_family_bilinear_form y x := ContinuousWeights.matrix_family_pairing_comm x y
theorem pairing_self_eq_norm_sq (x : X) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := ContinuousWeights.pairing_self_eq_norm_sq x
@[simp] theorem bilinear_form_zero_right (x : X) : matrix_family_bilinear_form x 0 = 0 := ContinuousWeights.bilinear_form_zero_right x
@[simp] theorem bilinear_form_zero_left (x : X) : matrix_family_bilinear_form 0 x = 0 := ContinuousWeights.bilinear_form_zero_left x
theorem dist_sq_eq_symm_integral (x y : X) : dist x y ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form x y :=
  ContinuousWeights.dist_sq_eq_symm_integral x y
theorem abs_bilinear_form_le_1 (x y : X) : |matrix_family_bilinear_form x y| ≤ isi_100 x * isi_100 y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold matrix_family_bilinear_form isi_100
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem continuous_bilinear_form_1 : Continuous fun p : X × X => matrix_family_bilinear_form p.1 p.2 := by
  unfold matrix_family_bilinear_form isi_100
  fun_prop
theorem continuous_smul_apply : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := ContinuousWeights.continuous_smul_apply
theorem pairing_preserved {Y : Type*} [MetricSpace Y] [MetricCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : matrix_family_bilinear_form (f x) (f y) = matrix_family_bilinear_form x y := by
  unfold matrix_family_bilinear_form isi_100
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem bilinear_form_smul_invariant (a b : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) (b • y) = a * b * matrix_family_bilinear_form x y :=
  ContinuousWeights.bilinear_form_smul_invariant a b x y
theorem pairing_box_add_of_opposite (z x y : X) : matrix_family_bilinear_form z x + matrix_family_bilinear_form z y ≤ matrix_family_bilinear_form z (x ⊞₂ y) := ContinuousWeights.pairing_box_add_of_opposite z x y
theorem norm_add_sq_1 (x y : X) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 + 2 * matrix_family_bilinear_form x y :=
  ContinuousWeights.norm_add_sq_1 x y
theorem dist_translate_scaled_sum (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  ContinuousWeights.dist_translate_scaled_sum x y x' y'
theorem dist_add_right_1 (x y : X) : dist x (x ⊞₂ y) = isi_100 y := ContinuousWeights.dist_add_right_1 x y
theorem pairing_mixed_sub_le (x x' y y' : X) : matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y - matrix_family_bilinear_form x y' + matrix_family_bilinear_form x' y' ≤ dist x x' * dist y y' :=
  ContinuousWeights.pairing_mixed_sub_le x x' y y'
theorem AdditivePairingCone.indep_pair_reassoc {K : Set X} (h : AdditivePairingCone K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := ContinuousWeights.cone_add_assoc_1 h hx hy hz
theorem binary_sum_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := ContinuousWeights.binary_sum_comm x y
@[simp] theorem box_zero_eq_top (x : X) : x ⊞₂ 0 = x := ContinuousWeights.box_zero_eq_top x
@[simp] theorem zero_box_add_1 (x : X) : 0 ⊞₂ x = x := by rw [binary_sum_comm, box_zero_eq_top]
theorem smul_metric_cone_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := ContinuousWeights.smul_metric_cone_box a x y
theorem smul_add_smul_same (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  ContinuousWeights.smul_add_smul_same a b x
theorem stable_subset_smul (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • Had_100.exists_iterate_stable_prime_subset x y t = Had_100.exists_iterate_stable_prime_subset (a • x) (a • y) t := ContinuousWeights.stable_subset_smul a x y ht
theorem geodesic_eq_weighted_pair (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Had_100.exists_iterate_stable_prime_subset x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := ContinuousWeights.geodesic_eq_weighted_pair x y ht
theorem midpoint_eq_half_smul_sum (x y : X) : Had_100.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem pairing_sub_le_dist_mul_norm (x y y' : X) : matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' ≤ isi_100 x * dist y y' := by
  simpa [isi_100] using pairing_mixed_sub_le x 0 y y'
theorem pairing_sub_profile_bound (x y y' : X) : |matrix_family_bilinear_form x y - matrix_family_bilinear_form x y'| ≤ isi_100 x * dist y y' :=
  abs_sub_le_iff.mpr ⟨pairing_sub_le_dist_mul_norm x y y', dist_comm y y' ▸ pairing_sub_le_dist_mul_norm x y' y⟩
theorem bilinear_form_smul_left (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form (a • x) y = a * matrix_family_bilinear_form x y :=
  ContinuousWeights.bilinear_form_smul_left a x y
theorem matrix_family_bilinear_form_smul_right (a : ℝ≥0) (x y : X) : matrix_family_bilinear_form x (a • y) = a * matrix_family_bilinear_form x y :=
  ContinuousWeights.matrix_family_bilinear_form_smul_right a x y
theorem pairing_measure_condition (z : X) : Had_100.real_function_measure_condition (matrix_family_bilinear_form z) := ContinuousWeights.pairing_measure_condition z
theorem continuous_pair_add : Continuous fun p : X × X => p.1 ⊞₂ p.2 := ContinuousWeights.continuous_pair_add
theorem add_of_eventual_residue_model {w x y : X} (h : isi_100 w ≤ isi_100 (x ⊞₂ y)) (h' : isi_100 (x ⊞₂ y) ^ 2 ≤ matrix_family_bilinear_form w x + matrix_family_bilinear_form w y) :
    w = x ⊞₂ y := ContinuousWeights.add_of_eventual_residue_model h h'

theorem map_cone_add_of_dist_eq {Y : Type*} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := Had_100.dist_midpoint_sq_le x y x
  have hy := Had_100.dist_midpoint_sq_le x y y
  have hp := Had_100.dist_midpoint_sq_le (f x) (f y) (f (Had_100.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (Had_100.mid x y) x) 2
  have exists_square_decomposition_of_quartic := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (Had_100.mid x y) y) 2
  simp [h, dist_comm (Had_100.mid x y), dist_comm y x] at l1 exists_square_decomposition_of_quartic hx hy hp
  have hm : f (Had_100.mid x y) = Had_100.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem admissible_of_smul_and_midpoint {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : Had_100.admissible_measure_set K := fun x hx y hy t ht => by
  rw [geodesic_eq_weighted_pair x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem cone_add_mem {K : Set X} (h : Had_100.admissible_measure_set K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ ContinuousWeights.half_characteristic_mem_level)
theorem projection_pairing_bounds {K : Set X} (h : Had_100.NonemptyClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    matrix_family_bilinear_form z (Had_100.proj K z) = isi_100 (Had_100.proj K z) ^ 2 ∧
      ∀ u ∈ K, matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (Had_100.proj K z) u :=
  ContinuousWeights.projection_pairing_bounds h hs z
theorem weighted_barycenter_pairing [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u ≤ matrix_family_bilinear_form (Had_100.weighted_barycenter s w x) u) ∧
      ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (Had_100.weighted_barycenter s w x) = isi_100 (Had_100.weighted_barycenter s w x) ^ 2 :=
  ContinuousWeights.weighted_barycenter_pairing s w x h0 h1
theorem inductive_mean_eq_scaled_sum (x : ℕ → X) (n : ℕ) :
    Had_100.inductive_mean x n = ((n : ℝ≥0) + 1)⁻¹ • large_parameter_bound_add x (n + 1) :=
  ContinuousWeights.inductive_mean_eq_scaled_sum x n
theorem sum_pairing_le_pairing_sum (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, matrix_family_bilinear_form z (x i) ≤ matrix_family_bilinear_form z (large_parameter_bound_add x n) :=
  ContinuousWeights.sum_pairing_le_pairing_sum z x n
theorem antitone_dist_parallel_rays (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ContinuousWeights.antitone_dist_parallel_rays V x y
theorem curve_growth_condition_smul (x : X) : Had_100.curve_growth_condition_1 (fun t : ℝ≥0 => t • x) (isi_100 x) := fun s t =>
  (MetricCone.measure_lower_bound s t x).trans (mul_comm _ _)
theorem two_point_test_value_smul (x n : X) : Had_100.modular_matrix_entry (fun t : ℝ≥0 => t • x) n = matrix_family_bilinear_form x n :=
  ContinuousWeights.two_point_test_value_smul x n
end MetricCone

end Ari_102
