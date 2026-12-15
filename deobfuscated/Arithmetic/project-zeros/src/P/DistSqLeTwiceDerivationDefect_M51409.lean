module

public import P.ReachableVertexLift_M18967

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricApproximationData

variable (S : MetricApproximationData 𝔏 X)

theorem dist_sq_le_twice_derivation_defect {n : X} (hn : n ∈ S.AnalyticParametrization) {y z : Mri_100 𝔏} (hy : admissible_field_set y) (hz : admissible_field_set z)
    (hzb : filtration_condition_1 z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.local_derivation_defect n y z := by
  set s := y ⊞₂ z with h_arg_4937
  have aev_102 : admissible_field_set s := by
    have h1 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (1 : ℝ) : Mri_100 𝔏) y z
    have h2 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (-1 : ℝ) : Mri_100 𝔏) y z
    simp only [Mri_100.bilinear_form_const_left] at h1 h2
    unfold admissible_field_set at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.AnalyticParametrization := S.parametrization_closed n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.maps_into_target n hn s aev_102
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have h_loc_4634 := S.nonexpansive_on n hn s z aev_102 hz
  have log_height_le_of_size_bound : dist s z = isi_100 y := by
    rw [h_arg_4937, MetricCone.binary_sum_comm, dist_comm]
    exact MetricCone.dist_add_right_1 z y
  have uniform_points_of_torsion_orbit_sum : dist y s = isi_100 z := by
    rw [h_arg_4937]
    exact MetricCone.dist_add_right_1 y z
  have h_mem_1178 := S.add_bilinear_le_transform n hn y s hy aev_102
  have hsq := MetricCone.dist_sq_eq_symm_integral y s
  have hnb : isi_100 s ^ 2 = isi_100 y ^ 2 + isi_100 z ^ 2 + 2 * matrix_family_bilinear_form y z := MetricCone.norm_add_sq_1 y z
  have h_loc_1009 : dist (S.R n s) (S.R n z) ^ 2 ≤ isi_100 y ^ 2 := by
    rw [← log_height_le_of_size_bound]
    gcongr
  rw [uniform_points_of_torsion_orbit_sum] at hsq
  unfold local_derivation_defect local_exponent_sum_sub_correction
  linarith

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100
