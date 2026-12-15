module

public import P.BinarySumComm_M19347
public import P.InductiveMeanPairMem_M29940

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone.ContinuousWeights
open Had_100

variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem projection_pairing_bounds {K : Set X} (h : NonemptyClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    matrix_family_bilinear_form z (proj K z) = isi_100 (proj K z) ^ 2 ∧ ∀ u ∈ K, matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (proj K z) u := by
  obtain ⟨hp, wed_100⟩ := proj_mem_and_sub_mem h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [MetricCone.zero_smul'] using hs 0 p hp
  have a0 := wed_100 0 h0
  have a2 := wed_100 _ (hs 2 p hp)
  rw [dist_sq_eq_symm_integral z p, dist_sq_eq_symm_integral p 0, dist_sq_eq_symm_integral z 0] at a0
  simp only [prime_local_map_zero, bilinear_form_zero_right] at a0
  rw [dist_sq_eq_symm_integral z p, dist_sq_eq_symm_integral p, dist_sq_eq_symm_integral z, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right,
    pairing_self_eq_norm_sq] at a2
  push_cast at a2
  have e : matrix_family_bilinear_form z p = isi_100 p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := wed_100 u hu
  rw [dist_sq_eq_symm_integral z p, dist_sq_eq_symm_integral p u, dist_sq_eq_symm_integral z u, e] at a
  linarith

omit [Had_100 X] in
theorem weighted_square_expansion {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      isi_100 u ^ 2 + ∑ i ∈ s, w i * isi_100 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * isi_100 u ^ 2 + w i * isi_100 (x i) ^ 2 - 2 * (w i * matrix_family_bilinear_form (x i) u) := fun i _ => by
    rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem weighted_barycenter_pairing [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u ≤ matrix_family_bilinear_form (weighted_barycenter s w x) u) ∧
      ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (weighted_barycenter s w x) = isi_100 (weighted_barycenter s w x) ^ 2 := by
  set b := weighted_barycenter s w x
  have wed_100 := fun z => barycenter_variance_le s w x h0 h1 z
  simp only [weighted_square_expansion s w x h1] at wed_100
  have a0 := wed_100 0
  have a2 := wed_100 ((2 : ℝ≥0) • b)
  simp only [bilinear_form_zero_right, mul_zero, Finset.sum_const_zero, prime_local_map_zero] at a0
  have e2 : ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrix_family_bilinear_form_smul_right]; push_cast; ring
  rw [e2, dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, pairing_self_eq_norm_sq] at a2
  rw [dist_sq_eq_symm_integral, prime_local_map_zero, bilinear_form_zero_left] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) b = isi_100 b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := wed_100 u
  rw [e, dist_sq_eq_symm_integral, matrix_family_pairing_comm u b] at a
  linarith

theorem two_point_test_value_smul (x n : X) : modular_matrix_entry (fun t : ℝ≥0 => t • x) n = matrix_family_bilinear_form x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => matrix_family_bilinear_form x n - isi_100 n ^ 2 / (2 * t)) atTop (𝓝 (matrix_family_bilinear_form x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [MetricCone.zero_smul']
  rw [dist_sq_eq_symm_integral n, dist_comm, ← isi_100, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm n x]
  field_simp
  ring

end Ari_102.MetricCone.ContinuousWeights
