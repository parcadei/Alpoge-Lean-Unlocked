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
  have key : ∀ u ∈ K, isi_100 (proj K z) ^ 2 + matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form z (proj K z) + matrix_family_bilinear_form (proj K z) u := fun u hu => by
    have := (proj_mem_and_sub_mem h z).2 u hu
    simp only [dist_sq_eq_symm_integral] at this
    linarith
  have h₀ := key _ (hs 0 _ (proj_mem h z))
  have h₂ := key _ (hs 2 _ (proj_mem h z))
  simp only [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [Had_100 X] in
theorem weighted_square_expansion {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      isi_100 u ^ 2 + ∑ i ∈ s, w i * isi_100 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u := by
  rw [← one_mul (isi_100 u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_sq_eq_symm_integral, matrix_family_pairing_comm]; ring

theorem weighted_barycenter_pairing [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u ≤ matrix_family_bilinear_form (weighted_barycenter s w x) u) ∧
      ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (weighted_barycenter s w x) = isi_100 (weighted_barycenter s w x) ^ 2 := by
  have key : ∀ u, isi_100 (weighted_barycenter s w x) ^ 2 + ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) u ≤
      ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (weighted_barycenter s w x) + matrix_family_bilinear_form (weighted_barycenter s w x) u := fun u => by
    have := barycenter_variance_le s w x h0 h1 u
    rw [weighted_square_expansion s w x h1, weighted_square_expansion s w x h1, dist_sq_eq_symm_integral, matrix_family_pairing_comm u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (a • weighted_barycenter s w x) = a * ∑ i ∈ s, w i * matrix_family_bilinear_form (x i) (weighted_barycenter s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [matrix_family_bilinear_form_smul_right]; ring
  have h₀ := key ((0 : ℝ≥0) • weighted_barycenter s w x)
  have h₂ := key ((2 : ℝ≥0) • weighted_barycenter s w x)
  rw [hsum, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem two_point_test_value_smul (x n : X) : modular_matrix_entry (fun t : ℝ≥0 => t • x) n = matrix_family_bilinear_form x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => matrix_family_bilinear_form x n - isi_100 n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (matrix_family_bilinear_form x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_sq_eq_symm_integral, zero_smul', prime_local_map_zero, bilinear_form_zero_left, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm n x]
  field_simp
  ring

end Ari_102.MetricCone.ContinuousWeights
