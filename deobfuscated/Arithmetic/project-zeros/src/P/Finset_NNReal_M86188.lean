module

public import P.FgAdjoinAndIsTranscendenceBasis_M45585

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricApproximationData

variable (S : MetricApproximationData 𝔏 X) {SmallRangeSequence : Set (Mri_100 𝔏)} {Y : Finset (Mri_100 𝔏)} {P : Finset (Mri_100 𝔏 × Mri_100 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem UniformTestBounds.drop (hΛ : Λ ∈ S.AnalyticParametrization) (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r)
    (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {A : ℝ≥0} {u z w : Mri_100 𝔏} (h_loc_504 : A • u ∈ Y) (hu : admissible_field_set u)
    (hz : z ∈ SmallRangeSequence) (hw : admissible_field_set w) (h_loc_2200 : A • w ∈ SmallRangeSequence) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.local_exponent_sum_sub_correction Λ z (S.R Λ (A • (u ⊞₂ w))) - S.local_exponent_sum_sub_correction Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : Mri_100 𝔏, admissible_field_set p → admissible_field_set q → admissible_field_set (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (1 : ℝ) : Mri_100 𝔏) p q
    have h2 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (-1 : ℝ) : Mri_100 𝔏) p q
    simp only [Mri_100.bilinear_form_const_left] at h1 h2
    unfold admissible_field_set at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨h_exists_169, -⟩ := hL
  obtain ⟨h_loc_17009, -⟩ := h_exists_169 _ h_loc_504
  obtain ⟨bounded_integral_weighted_coeff, -, hzr, h_lt_201⟩ := valuation_test_element z hz
  obtain ⟨h_arg_7214, h_arg_790, -, h_arg_1357⟩ := valuation_test_element _ h_loc_2200
  have hr' : 0 ≤ r' := (MetricCone.matrix_norm_nonneg z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.reachable_vertex_lift SmallRangeSequence Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, h_loc_2200, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2 := Or.inl hn1
  have h_le_2388 : S.R (S.R Λ (A • w)) z ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := h_arg_790
  have hnB : S.R Λ (A • w) ∈ S.AnalyticParametrization := S.parametrization_closed Λ hΛ _ h_arg_7214 a ha
  have h_loc_15175 := (abs_le.mp (h_arg_1357 _ h_loc_504)).1
  have h_le_4217 : |matrix_family_bilinear_form (A • u) z| ≤ κ := h_lt_201 _ h_loc_504
  have hg1 : S.local_exponent_sum_sub_correction (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.height_bound_of_local_bounds _ h_le_2388 _ h_loc_504
    have h2 := S.add_bilinear_le_transform Λ hΛ (A • u) (A • w) h_loc_17009 h_arg_7214
    unfold local_exponent_sum_sub_correction at h1 ⊢
    linarith
  have hswap := S.bounded_radius_estimate hnB h_loc_17009 bounded_integral_weighted_coeff h_le_4217 hg1 (by linarith)
    (by linarith : isi_100 z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have h_le_7055 : e + κ + κ = e + 2 * κ := by ring
  rw [h_le_7055] at hswap
  have hei_109 := S.add_bilinear_le_transform _ hnB z (A • u) bounded_integral_weighted_coeff h_loc_17009
  have h_le_7754 : -κ ≤ matrix_family_bilinear_form z (A • u) := by
    rw [MetricCone.matrix_family_pairing_comm]
    exact (abs_le.mp h_le_4217).1
  have height_bound_scaled_monomial : A • (u ⊞₂ w) = A • u ⊞₂ A • w := MetricCone.smul_metric_cone_box A u w
  have h_loc_20176 : S.local_derivation_defect Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.height_bound_of_local_bounds _ hn2 _ h_loc_504
    unfold local_derivation_defect
    linarith
  have has_deriv_at_linear_mul_difference := S.dist_sq_le_twice_derivation_defect hΛ h_loc_17009 h_arg_7214 ⟨a, ha⟩
  rw [← height_bound_scaled_monomial] at has_deriv_at_linear_mul_difference
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.maps_into_target Λ hΛ
    rw [height_bound_scaled_monomial]
    exact hcb _ _ h_loc_17009 h_arg_7214
  have par_101 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.maps_into_target _ hnB _ h_loc_17009
  have hlip := S.abs_sub_le_mul_dist _ hm1 _ par_101 z 0 bounded_integral_weighted_coeff Mri_100.projection_eq_zero_of_galois
  rw [S.eq_zero_of_derivation_relation _ hm1, S.eq_zero_of_derivation_relation _ par_101, sub_zero, sub_zero] at hlip
  have exc_100 : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold local_exponent_sum_sub_correction at hswap ⊢
  rw [abs_le] at exc_100 ⊢
  constructor <;> linarith [exc_100.1, exc_100.2]

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100
