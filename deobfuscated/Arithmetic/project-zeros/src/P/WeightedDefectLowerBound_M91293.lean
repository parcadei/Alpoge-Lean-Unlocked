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

theorem weighted_defect_lower_bound {n : X} (hn : n ∈ S.AnalyticParametrization) {y z : Mri_100 𝔏} (hy : admissible_field_set y) (hz : admissible_field_set z)
    (hzb : filtration_condition_1 z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.local_exponent_sum_sub_correction n y m + S.local_exponent_sum_sub_correction n z m - dist n m ^ 2 / (2 * t) - S.local_derivation_defect n y (t • z) ≤
      S.local_exponent_sum_sub_correction n (y ⊞₂ z) m := by
  have h_le_6537 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : admissible_field_set (y ⊞₂ z) := by
    unfold admissible_field_set at *
    rw [Mri_100.filtration_sum_projection, hy, hz, add_zero]
  have h_loc_7232 : admissible_field_set (t • z) := admissible_field_set_smul hz t
  have h_loc_6305 : n ∈ S.Z := S.parametrization_subset hn
  have h_loc_22801 : S.R n (t • z) ∈ S.Z := S.maps_into_target n hn _ h_loc_7232
  have h2 := S.add_bilinear_le_transform n hn (y ⊞₂ z) (t • z) hs h_loc_7232
  rw [MetricCone.matrix_family_bilinear_form_smul_right] at h2
  have h3 := S.cmp n hn m hm (t • z) h_loc_7232
  rw [S.bound_smul m hm t z hz, S.bound_smul n h_loc_6305 t z hz, MetricCone.gauss_valuation_smul, dist_comm m n] at h3
  have h4 := S.abs_sub_le_mul_dist m hm (S.R n (t • z)) h_loc_22801 y (y ⊞₂ z) hy hs
  rw [MetricCone.dist_add_right_1] at h4
  have h_loc_2751 := le_trans (le_abs_self _) h4
  have abv_100 : matrix_family_bilinear_form (y ⊞₂ z) z = isi_100 z ^ 2 + matrix_family_bilinear_form y z := by
    have e1 := MetricCone.dist_sq_eq_symm_integral z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = isi_100 y := by
      rw [MetricCone.binary_sum_comm]
      exact MetricCone.dist_add_right_1 z y
    have spe_100 := MetricCone.norm_add_sq_1 y z
    rw [e2] at e1
    rw [MetricCone.matrix_family_pairing_comm (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have h_mem_1466 : isi_100 z * D ≤ D ^ 2 / (2 * t) + t * isi_100 z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * isi_100 z ^ 2 / 2 - isi_100 z * D = (D - t * isi_100 z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * isi_100 z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * isi_100 z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * isi_100 z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * isi_100 z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * isi_100 z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h_lt_810 : (t : ℝ) * matrix_family_bilinear_form (y ⊞₂ z) z = t * isi_100 z ^ 2 + t * matrix_family_bilinear_form y z := by
    rw [abv_100]
    ring
  unfold local_exponent_sum_sub_correction local_derivation_defect local_exponent_sum_sub_correction
  rw [MetricCone.matrix_family_bilinear_form_smul_right]
  linarith

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100
