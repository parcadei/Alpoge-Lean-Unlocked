module
public import P.IndicatorCoordinateEstimate_M06328
public import P.ContinuousProjectiveWeightSum_M32328

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem projective_coordinate_estimate {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, AlgebraicCoordinateData B γ (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => (ω v • ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ v ⊞₂ β v • ContinuousMeasureTheory_1.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (projective_weight_sum_2 N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + isi_100 (real_place_factor p N y s) ^ 2 := by
  rw [ContinuousPrimeMeasures.indicator_coordinate_estimate B hγ hI N ω β hy s]
  have hV : Mri_100.compatible_ring_filtrations (V B γ) (V' B γ) := compatible_vector_covector_pair B hγ
  set Y := real_place_factor p N y s with h_loc_21456
  set u := weighted_point_map N ω s
  set δ := projective_weight_sum_2 N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨h_le_928, h_le_4025, h_loc_6219, h_arg_12162⟩ := ContinuousPrimeMeasures.real_place_pairings_eq_zero B hγ hy s u
  obtain ⟨t, ht⟩ := ContinuousPrimeMeasures.exists_affine_section_of_derivation_ne_zero hγ u
  obtain ⟨h_lt_234, h_le_3852, -, -⟩ := ContinuousPrimeMeasures.real_place_pairings_eq_zero B hγ hy s t
  have h_le_6967 : matrix_family_bilinear_form Y (change_box_modulus B γ u) = 0 := ContinuousPrimeMeasures.bilinear_form_vanishes_on_box_change B hγ ht h_le_928 h_le_4025 h_lt_234 h_le_3852
  obtain ⟨h_loc_21044, h_loc_8765⟩ := ContinuousPrimeMeasures.box_modulus_pairings_vanish B hγ u
  have h_loc_11431 : MetricCone.HomogeneousEliminationData (V B γ) (V' B γ) (δ • change_box_modulus B γ u ⊞₂ Y) :=
    ContinuousPrimeMeasures.homogeneous_elimination_add hV (ContinuousPrimeMeasures.homogeneous_elimination_smul_2 (homogeneous_elimination_transforms B hγ hγ u).1 _) (homogeneous_elimination_real_place N s hV fun v wed_100 => AlgebraicCoordinateData.homogeneous_elimination_transforms hγ (hy v wed_100))
  have hWV : matrix_family_bilinear_form (δ • change_box_modulus B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := pairing_box_add_of_opposite (V B γ) (δ • change_box_modulus B γ u) Y
    have h2 := pairing_box_add_of_opposite (V' B γ) (δ • change_box_modulus B γ u) Y
    rw [matrix_family_pairing_comm (V B γ) (δ • change_box_modulus B γ u), matrix_family_pairing_comm (V B γ) Y, matrix_family_pairing_comm (V B γ) (_ ⊞₂ _), bilinear_form_smul_left, h_loc_21044, h_loc_6219] at h1
    rw [matrix_family_pairing_comm (V' B γ) (δ • change_box_modulus B γ u), matrix_family_pairing_comm (V' B γ) Y, matrix_family_pairing_comm (V' B γ) (_ ⊞₂ _), bilinear_form_smul_left, h_loc_8765, h_arg_12162] at h2
    unfold MetricCone.HomogeneousEliminationData at h_loc_11431
    linarith
  have eva_108 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_le_4700 : isi_100 (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(pair_decomposition_of_ne B hγ eva_108).1, norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_generators_eq_integral B hγ hγ, bilinear_generators_eq_integral B hγ hγ,
      bilinear_generators_eq_integral B hγ hγ, if_pos rfl, if_pos rfl, if_neg eva_108]
    ring
  have h_le_2234 : isi_100 (change_box_modulus B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => isi_100 x ^ 2) (change_box_add_half B hγ u).1
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, h_loc_21044, ← pairing_self_eq_norm_sq (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ u), bilinear_generators_eq_integral B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, h_le_4700] at h
    push_cast at h
    linarith
  rw [norm_add_sq_1, norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hWV, bilinear_form_smul_left, matrix_family_pairing_comm (change_box_modulus B γ u) Y, h_le_6967,
    mul_pow, mul_pow, h_le_4700, h_le_2234, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem measurable_bounded_weighted_sum {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    measurable_bounded_on_fundamental_interval p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact measurable_bounded_on_fundamental_interval.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem mul_sum_eq_zero_of_disjoint {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem value_zero_1 : V B 0 = 0 := by
  have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : measurable_bounded_on_fundamental_interval p (0 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 0
  rw [(pair_decomposition_of_ne B h0 hei_103).1]
  have hz : ∀ t, B.F 0 (projective_line_vector_1 t) = 0 := fun t => integral_transform_eq_zero B h0 (basis_add_smul_ne_zero t) (fun _ _ => rfl)
  show B.F 0 (projective_line_vector_1 _) ⊞₂ B.F 0 (projective_line_vector_1 _) = 0
  rw [hz, hz, box_zero_eq_top]

theorem projective_weight_sum_zero (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    projective_weight_sum_3 N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [projective_weight_sum_3, projective_weight_sum_zero_1]

theorem indicator_coordinate_data {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, projective_weight_sum_3 N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (polynomial_expression_bound_map_of_monomials B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (projective_line_vector_1 v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : measurable_bounded_on_fundamental_interval p (0 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 0
      rw [integral_transform_eq_zero B h0 (basis_add_smul_ne_zero v) (fun _ _ => rfl), value_zero_1, box_zero_eq_top, binary_sum_comm,
        box_zero_eq_top]
    rw [real_place_factor_congr_1 N s e]
    simp only [projective_weight_sum_zero, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h_lt_1192 : ∀ v, measurable_bounded_on_fundamental_interval p (∑ j ∈ S, a v j • γ j) := fun v => measurable_bounded_weighted_sum γ hγ (a v) S
    have h_le_6888 : ∀ v, measurable_bounded_on_fundamental_interval p (∑ j ∈ S, b v j • γ j) := fun v => measurable_bounded_weighted_sum γ hγ (b v) S
    have e1 : real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        real_place_factor p N (fun v => (a v i • polynomial_expression_bound_map_of_monomials B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((polynomial_expression_bound_map_of_monomials B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      real_place_factor_congr_1 N s fun v wed_100 => filtration_estimate_of_indep B (hγ i) (hγ i) (h_lt_1192 v) (h_le_6888 v) _ _ (hy v wed_100) v
    have hy' : ∀ v ∈ N, AlgebraicCoordinateData B (γ i) ((polynomial_expression_bound_map_of_monomials B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v wed_100 => coordinate_data_specialization B (hγ i) (h_lt_1192 v) (h_le_6888 v) (mul_sum_eq_zero_of_disjoint γ hdisj (a v) hi)
        (mul_sum_eq_zero_of_disjoint γ hdisj (b v) hi) (hy v wed_100) v
    have h2 := projective_coordinate_estimate B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have spe_100 : ∫ μ, projective_weight_sum_3 N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (projective_weight_sum_2 N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, projective_weight_sum_3 N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((int_101 (hγ i) (hγ i) B.measure_compl_ico_eq_zero).const_mul _)
        (integrable_projective_weight_sum_1 B N h_lt_1192 h_le_6888)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        weight_disjoint_support N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => mul_sum_eq_zero_of_disjoint γ hdisj (a v) hi μ) (fun v μ => mul_sum_eq_zero_of_disjoint γ hdisj (b v) hi μ) μ)
    rw [spe_100]
    ring

end com_125.Cone.ContinuousPrimeMeasures
