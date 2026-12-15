module
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.DistTranslateScaledSum_M24241
public import P.SpecialLinearIntertwining_M92491

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

theorem bilinear_form_eq_zero_of_opposite_bounds {n n' z : M.F} (h : MetricCone.HomogeneousEliminationData n n' z) (h₁ : 0 ≤ matrix_family_bilinear_form z n) (h₂ : 0 ≤ matrix_family_bilinear_form z n') :
    matrix_family_bilinear_form z n = 0 := by
  unfold MetricCone.HomogeneousEliminationData at h; linarith

theorem homogeneous_elimination_add {n n' x y : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hx : MetricCone.HomogeneousEliminationData n n' x) (hy : MetricCone.HomogeneousEliminationData n n' y) :
    MetricCone.HomogeneousEliminationData n n' (x ⊞₂ y) := by
  unfold MetricCone.HomogeneousEliminationData at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := pairing_box_add_of_opposite (x ⊞₂ y) n n'
  rw [h0, bilinear_form_zero_right] at h1
  have h2 := pairing_box_add_of_opposite n x y
  have h3 := pairing_box_add_of_opposite n' x y
  rw [matrix_family_pairing_comm n x, matrix_family_pairing_comm n y, matrix_family_pairing_comm n (x ⊞₂ y)] at h2
  rw [matrix_family_pairing_comm n' x, matrix_family_pairing_comm n' y, matrix_family_pairing_comm n' (x ⊞₂ y)] at h3
  linarith

theorem homogeneous_elimination_smul_2 {n n' x : M.F} (hx : MetricCone.HomogeneousEliminationData n n' x) (a : ℝ≥0) : MetricCone.HomogeneousEliminationData n n' (a • x) := by
  unfold MetricCone.HomogeneousEliminationData at *
  rw [bilinear_form_smul_left, bilinear_form_smul_left, ← mul_add, hx, mul_zero]


section GaloisEquivariantPlaneData
variable (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {y : M.F}
include hγ

theorem exists_affine_section_of_derivation_ne_zero (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem compatible_linear_fraction_pair {s t : OnePoint (ZMod p)} (h : t ≠ s) : Mri_100.compatible_ring_filtrations (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ t) :=
  B.adj_100 hγ (projective_point_condition_2 t) (projective_functional_ne_zero_1 h)

theorem AlgebraicCoordinateData.pairing_vanishes_on_generators (hy : AlgebraicCoordinateData B γ y) (s : OnePoint (ZMod p)) : matrix_family_bilinear_form y (polynomial_expression_bound_map_of_monomials B γ s) = 0 ∧ matrix_family_bilinear_form y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := exists_affine_section_of_derivation_ne_zero hγ s
  have h1 := AlgebraicCoordinateData.elimination_of_distinct_indices hγ hy ht
  have h2 := AlgebraicCoordinateData.elimination_of_distinct_indices hγ hy (Ne.symm ht)
  exact ⟨bilinear_form_eq_zero_of_opposite_bounds h1 (hy s).1 (hy t).2,
    by have := bilinear_form_eq_zero_of_opposite_bounds h2 (hy t).1 (hy s).2; unfold MetricCone.HomogeneousEliminationData at h2; linarith⟩

theorem AlgebraicCoordinateData.shadow_frame_of_admissible_sequence (hy : AlgebraicCoordinateData B γ y) : matrix_family_bilinear_form y (V B γ) = 0 ∧ matrix_family_bilinear_form y (V' B γ) = 0 := by
  have eva_108 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := pair_decomposition_of_ne B hγ eva_108
  have h1 := pairing_box_add_of_opposite y (polynomial_expression_bound_map_of_monomials B γ ((0 : ZMod p) : OnePoint (ZMod p))) (polynomial_expression_bound_map_of_monomials B γ OnePoint.infty)
  have h2 := pairing_box_add_of_opposite y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := AlgebraicCoordinateData.homogeneous_elimination_transforms hγ hy
  unfold MetricCone.HomogeneousEliminationData at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, AlgebraicCoordinateData B γ (z v))
include hz

theorem real_place_pairings_eq_zero (s u : OnePoint (ZMod p)) : matrix_family_bilinear_form (real_place_factor p N z s) (polynomial_expression_bound_map_of_monomials B γ u) = 0 ∧ matrix_family_bilinear_form (real_place_factor p N z s) (hyp B γ u) = 0 ∧
    matrix_family_bilinear_form (real_place_factor p N z s) (V B γ) = 0 ∧ matrix_family_bilinear_form (real_place_factor p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_affine_section_of_derivation_ne_zero hγ u
  have hlh : polynomial_expression_bound_map_of_monomials B γ u ⊞₂ hyp B γ t = 0 := compatible_linear_fraction_pair B hγ ht
  have hlo_137 : polynomial_expression_bound_map_of_monomials B γ t ⊞₂ hyp B γ u = 0 := compatible_linear_fraction_pair B hγ (Ne.symm ht)
  have h_le_4700 : V B γ ⊞₂ V' B γ = 0 := compatible_vector_covector_pair B hγ
  refine ⟨IntegrablePrimeWeights.real_place_form_eq_zero hlh (fun v wed_100 => ⟨(AlgebraicCoordinateData.pairing_vanishes_on_generators B hγ (hz v wed_100) u).1, (AlgebraicCoordinateData.pairing_vanishes_on_generators B hγ (hz v wed_100) t).2⟩) s,
    IntegrablePrimeWeights.real_place_form_eq_zero ((binary_sum_comm _ _).trans hlo_137) (fun v wed_100 => ⟨(AlgebraicCoordinateData.pairing_vanishes_on_generators B hγ (hz v wed_100) u).2,
      (AlgebraicCoordinateData.pairing_vanishes_on_generators B hγ (hz v wed_100) t).1⟩) s,
    IntegrablePrimeWeights.real_place_form_eq_zero h_le_4700 (fun v wed_100 => AlgebraicCoordinateData.shadow_frame_of_admissible_sequence B hγ (hz v wed_100)) s,
    IntegrablePrimeWeights.real_place_form_eq_zero ((binary_sum_comm _ _).trans h_le_4700) (fun v wed_100 => (AlgebraicCoordinateData.shadow_frame_of_admissible_sequence B hγ (hz v wed_100)).symm) s⟩

end GaloisEquivariantPlaneData


theorem real_place_factor_reindex {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, MetricCone.HomogeneousEliminationData n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => z v ⊞₂ c v • n) s = real_place_factor p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold real_place_factor
  have h := Pri_101.PrimeResidueArithmetic.special_linear_intertwining (p := p) (N := N.map (exists_intermediate_field_with_indep_generators p)) (z := fun u => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) hn
    (by intro u hu; obtain ⟨v, wed_100, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v wed_100)
    (fun u => c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) (exists_intermediate_field_with_indep_generators p s)
  rw [h, Finset.sum_map]
  simp

section PrimePolynomialMeasure
variable (B : NormalizedActionData p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
include hγ

theorem bilinear_form_vanishes_on_box_change {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : matrix_family_bilinear_form z (polynomial_expression_bound_map_of_monomials B γ u) = 0)
    (hh : matrix_family_bilinear_form z (hyp B γ u) = 0) (hl' : matrix_family_bilinear_form z (polynomial_expression_bound_map_of_monomials B γ t) = 0) (hh' : matrix_family_bilinear_form z (hyp B γ t) = 0) : matrix_family_bilinear_form z (change_box_modulus B γ u) = 0 := by
  have e1 : 0 ≤ matrix_family_bilinear_form z (change_box_modulus B γ u) := by
    unfold change_box_modulus; rw [matrix_family_bilinear_form_smul_right]
    have := pairing_box_add_of_opposite z (polynomial_expression_bound_map_of_monomials B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ matrix_family_bilinear_form z (change_box_modulus B γ t) := by
    unfold change_box_modulus; rw [matrix_family_bilinear_form_smul_right]
    have := pairing_box_add_of_opposite z (polynomial_expression_bound_map_of_monomials B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : change_box_modulus B γ u ⊞₂ change_box_modulus B γ t = 0 := compatible_pair_change_modulus B hγ (Ne.symm ht)
  have spe_100 := pairing_box_add_of_opposite z (change_box_modulus B γ u) (change_box_modulus B γ t)
  rw [h0, bilinear_form_zero_right] at spe_100
  linarith

theorem box_modulus_pairings_vanish (u : OnePoint (ZMod p)) : matrix_family_bilinear_form (change_box_modulus B γ u) (V B γ) = 0 ∧ matrix_family_bilinear_form (change_box_modulus B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_affine_section_of_derivation_ne_zero hγ u
  obtain ⟨hV, hV'⟩ := pair_decomposition_of_ne B hγ (Ne.symm ht)
  have to_homogeneous_elimination_data := (homogeneous_elimination_transforms B hγ hγ u).1
  unfold MetricCone.HomogeneousEliminationData at to_homogeneous_elimination_data
  have h_loc_7439 := bilinear_generators_eq_integral B hγ hγ u u
  have h_loc_5129 := pairing_eq_neg_integral B hγ hγ t u
  have h_loc_20073 := pairing_eq_neg_integral B hγ hγ u u
  have h_loc_16085 := pairing_eq_neg_integral B hγ hγ u t
  have h_le_3400 := bilinear_form_hyp B hγ hγ u u
  have h_loc_5854 := bilinear_form_hyp B hγ hγ u t
  have h_loc_12993 := bilinear_generators_eq_integral B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at h_loc_7439 h_loc_5129 h_loc_20073 h_loc_16085 h_le_3400 h_loc_5854 h_loc_12993
  have a1 : 0 ≤ matrix_family_bilinear_form (change_box_modulus B γ u) (V B γ) := by
    rw [matrix_family_pairing_comm]; unfold change_box_modulus; rw [matrix_family_bilinear_form_smul_right]
    have evr_100 := pairing_box_add_of_opposite (V B γ) (polynomial_expression_bound_map_of_monomials B γ u) (hyp B γ u)
    have blm_100 := pairing_box_add_of_opposite (hyp B γ u) (polynomial_expression_bound_map_of_monomials B γ u) (polynomial_expression_bound_map_of_monomials B γ t)
    rw [← hV] at blm_100
    have def_100 := pairing_box_add_of_opposite (polynomial_expression_bound_map_of_monomials B γ u) (polynomial_expression_bound_map_of_monomials B γ u) (polynomial_expression_bound_map_of_monomials B γ t)
    rw [← hV] at def_100
    rw [matrix_family_pairing_comm (V B γ) (polynomial_expression_bound_map_of_monomials B γ u), matrix_family_pairing_comm (V B γ) (hyp B γ u)] at evr_100
    rw [matrix_family_pairing_comm (hyp B γ u) (polynomial_expression_bound_map_of_monomials B γ u), matrix_family_pairing_comm (hyp B γ u) (polynomial_expression_bound_map_of_monomials B γ t)] at blm_100
    have : 0 ≤ matrix_family_bilinear_form (V B γ) (polynomial_expression_bound_map_of_monomials B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ matrix_family_bilinear_form (change_box_modulus B γ u) (V' B γ) := by
    rw [matrix_family_pairing_comm]; unfold change_box_modulus; rw [matrix_family_bilinear_form_smul_right]
    have evr_100 := pairing_box_add_of_opposite (V' B γ) (polynomial_expression_bound_map_of_monomials B γ u) (hyp B γ u)
    have blm_100 := pairing_box_add_of_opposite (polynomial_expression_bound_map_of_monomials B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at blm_100
    have def_100 := pairing_box_add_of_opposite (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at def_100
    rw [matrix_family_pairing_comm (V' B γ) (polynomial_expression_bound_map_of_monomials B γ u), matrix_family_pairing_comm (V' B γ) (hyp B γ u)] at evr_100
    have : 0 ≤ matrix_family_bilinear_form (V' B γ) (polynomial_expression_bound_map_of_monomials B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end PrimePolynomialMeasure

end com_125.Cone.ContinuousPrimeMeasures
