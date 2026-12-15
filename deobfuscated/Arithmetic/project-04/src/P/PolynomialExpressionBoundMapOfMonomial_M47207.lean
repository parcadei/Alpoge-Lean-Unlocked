module

public import P.AdjointRelationOfTraceSqEq_M13756
public import P.PowMulMemOfSpanMulLe_M99325

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

section Curves_1
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem inv_fun_apply_projective_lift (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v
theorem real_place_factor_congr_1 (h : ∀ v ∈ N, z v = z' v) : real_place_factor p N z s = real_place_factor p N z' s :=
  finite_point_modification_congr p _ _ _ _ (Finset.forall_mem_map.2 fun v wed_100 => by simpa using h v wed_100)
theorem dist_place_factor_le_sum : dist (real_place_factor p N z s) (real_place_factor p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (dist_finite_modification_le p _ _ _ _).trans_eq (by simp)
theorem finite_point_modification_zero_1 : real_place_factor p N (fun _ => (0 : M.F)) s = 0 := finite_point_modification_zero p _ _
theorem real_place_factor_congr (s') : isi_100 (real_place_factor p N z s) = isi_100 (real_place_factor p N z s') := finite_modification_basepoint_independent p _ _ _ _
variable {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, HomogeneousEliminationData n n' (z v))
include hn hk
theorem homogeneous_elimination_real_place : HomogeneousEliminationData n n' (real_place_factor p N z s) :=
  (hn.filtration_split_iff _).1 (weighted_condition_finite_modification p _ _ _ hn (Finset.forall_mem_map.2 fun v wed_100 => by
    simpa using (hn.filtration_split_iff _).2 (hk v wed_100)))
theorem real_place_factor_translate (c : ℝ≥0) : real_place_factor p N (fun v => z v ⊞₂ c • n) s = real_place_factor p N z s ⊞₂ (N.card * c) • n := by
  have := finite_modification_add_smul p (N.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) hn
    (Finset.forall_mem_map.2 fun v wed_100 => by simpa using (hn.filtration_split_iff _).2 (hk v wed_100)) fun _ => c
  simpa [real_place_factor] using this
end Curves_1

section binary_value_condition_2
variable {s t : OnePoint (ZMod p)}
theorem projective_functional_self (s : OnePoint (ZMod p)) : projective_functional s (projective_line_vector_1 s) = 0 := projective_pairing_eq_zero_iff.2 rfl
theorem projective_functional_ne_zero_1 (h : s ≠ t) : projective_functional s (projective_line_vector_1 t) ≠ 0 := mt projective_pairing_eq_zero_iff.1 h
theorem linear_independent_projective_vectors (h : s ≠ t) : LinearIndependent (ZMod p) ![projective_line_vector_1 s, projective_line_vector_1 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (projective_functional s) e
    have h₂ := congrArg (projective_functional t) e
    simp only [map_add, _root_.map_smul, projective_functional_self, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (projective_functional_ne_zero_1 h.symm), (mul_eq_zero.1 h₁).resolve_right (projective_functional_ne_zero_1 h)⟩
theorem projective_functionals_linear_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projective_functional s, projective_functional t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (projective_line_vector_1 s)
    have h₂ := LinearMap.congr_fun e (projective_line_vector_1 t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, projective_functional_self, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (projective_functional_ne_zero_1 h), (mul_eq_zero.1 h₁).resolve_right (projective_functional_ne_zero_1 h.symm)⟩
end binary_value_condition_2

variable (B : NormalizedActionData p M)
abbrev polynomial_expression_bound_map_of_monomials (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projective_line_vector_1 s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projective_functional s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (indexed_coordinate_functional p 0) ⊞₂ B.H γ (indexed_coordinate_functional p 1)
def change_box_modulus (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (polynomial_expression_bound_map_of_monomials B γ s ⊞₂ hyp B γ s)
abbrev base_field_image (x : B.M₀.F) : M.F := Fin_101.map_mem_cone_of_maps_generators B.φ (B.eta_100 Unit) x
include B in
theorem pairing_singleton_eq_integral : M.paired_integrals_eq_diagonal = 1 := by
  rw [← B.mass, Fin_101.paired_integrals_eq_diagonal, Fin_101.paired_integrals_eq_diagonal, ← B.eta_100 Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem eq_piecewise_filtration (d) : B.F γ d = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem bounded_weight_decomposition (φ) : B.H γ φ = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem analytic_transform_apply : V B γ = base_field_image B (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V := by rw [V, eq_piecewise_filtration B hγ, eq_piecewise_filtration B hγ, ← map_binary_sum]; rfl
theorem valuation_eq_transfer_on_pair : V' B γ = base_field_image B (B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).V' := by rw [V', bounded_weight_decomposition B hγ, bounded_weight_decomposition B hγ, ← map_binary_sum]; rfl
theorem affine_equation_factorization (s) : change_box_modulus B γ s = base_field_image B ((B.B.frame_vanishing_and_independence ⟨γ, hγ⟩).change_box_modulus s) := by
  rw [change_box_modulus, polynomial_expression_bound_map_of_monomials, hyp, eq_piecewise_filtration B hγ, bounded_weight_decomposition B hγ, ← map_binary_sum, ← map_cone_smul]; rfl
theorem compatible_vector_covector_pair : Mri_100.compatible_ring_filtrations (V B γ) (V' B γ) := by
  rw [analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ]
  exact (compatible_pair_map_iff _ _).2 (EquivariantVectorCovectorFamily.compatible_vector_covector_pair _)
theorem compatible_pair_change_modulus (h : s ≠ t) : Mri_100.compatible_ring_filtrations (change_box_modulus B γ s) (change_box_modulus B γ t) := by
  rw [affine_equation_factorization B hγ, affine_equation_factorization B hγ]
  exact (compatible_pair_map_iff _ _).2 (EquivariantVectorCovectorFamily.compatible_pair_of_ne_1 _ h)
theorem change_box_add_half (s) : change_box_modulus B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = polynomial_expression_bound_map_of_monomials B γ s ∧
    change_box_modulus B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [affine_equation_factorization B hγ, analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ, polynomial_expression_bound_map_of_monomials, hyp, eq_piecewise_filtration B hγ, bounded_weight_decomposition B hγ, ← map_cone_smul, ← map_cone_smul, ← map_binary_sum,
    ← map_binary_sum, (EquivariantVectorCovectorFamily.change_box_add_half _ s).1, (EquivariantVectorCovectorFamily.change_box_add_half _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem homogeneous_elimination_transforms (s) : HomogeneousEliminationData (V B γ) (V' B γ) (change_box_modulus B γ' s) ∧ HomogeneousEliminationData (V B γ) (V' B γ) (polynomial_expression_bound_map_of_monomials B γ' s) ∧
    HomogeneousEliminationData (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.local_sections_of_radial_contraction ⟨γ', hγ'⟩ ⟨γ, hγ⟩).weighted_conditions_of_theta_law s
  simp only [HomogeneousEliminationData, ← (compatible_vector_covector_pair B hγ).filtration_split_iff]
  rw [analytic_transform_apply B hγ, valuation_eq_transfer_on_pair B hγ, affine_equation_factorization B hγ', polynomial_expression_bound_map_of_monomials, hyp, eq_piecewise_filtration B hγ', bounded_weight_decomposition B hγ']
  exact ⟨(map_weighted_matrix_condition _ _).2 h.1, (map_weighted_matrix_condition _ _).2 h.2.1, (map_weighted_matrix_condition _ _).2 h.2.2⟩
theorem pair_decomposition_of_ne (h : s ≠ t) : V B γ = polynomial_expression_bound_map_of_monomials B γ s ⊞₂ polynomial_expression_bound_map_of_monomials B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := compatible_vector_covector_pair B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (binary_sum_comm _ _).trans o
  have transformed_pair_mem : change_box_modulus B γ s ⊞₂ change_box_modulus B γ t = 0 := compatible_pair_change_modulus B hγ h
  have translated_coordinate_estimate := (homogeneous_elimination_transforms B hγ hγ s).1
  have kt := (homogeneous_elimination_transforms B hγ hγ t).1
  rw [← (change_box_add_half B hγ s).1, ← (change_box_add_half B hγ t).1, ← (change_box_add_half B hγ s).2, ← (change_box_add_half B hγ t).2,
    ray_translations_add _ _ _ (HomogeneousEliminationData.pairing_add_of_complementary o translated_coordinate_estimate kt), ray_translations_add _ _ _ (HomogeneousEliminationData.pairing_add_of_complementary o' translated_coordinate_estimate.symm kt.symm), transformed_pair_mem]
  norm_num

section Products
open Classical
include hγ'
theorem bilinear_generators_eq_integral (s t) :
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (polynomial_expression_bound_map_of_monomials B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.bilinear_form_eq_integral_mul hγ hγ' (basis_add_smul_ne_zero s), B.bilinear_eq_zero_of_linear_independent hγ hγ' (linear_independent_projective_vectors h)]
theorem pairing_eq_neg_integral (s t) :
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.pairing_zero_of_chart_vanishes hγ hγ' (projective_point_condition_2 t) (basis_add_smul_ne_zero s) (projective_pairing_eq_zero_iff.2 h.symm),
    B.theta_pairing_eq_ite hγ hγ' (projective_point_condition_2 t) (projective_functional_ne_zero_1 (Ne.symm h))]
theorem bilinear_form_hyp (s t) :
    matrix_family_bilinear_form (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.pairing_eq_integral_mul hγ hγ' (projective_point_condition_2 s),
    B.bilinear_form_eq_zero_of_independent hγ hγ' (projective_point_condition_2 s) (projective_point_condition_2 t) (projective_functionals_linear_independent h)]
theorem hyperbolic_pairings_eq_zero (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (polynomial_expression_bound_map_of_monomials B γ' t) = 0 ∧
    matrix_family_bilinear_form (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ' t) = 0 ∧ matrix_family_bilinear_form (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [bilinear_generators_eq_integral B hγ hγ', pairing_eq_neg_integral B hγ hγ', bilinear_form_hyp B hγ hγ', this]
end Products

omit hγ in
def AlgebraicCoordinateData (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ matrix_family_bilinear_form y (polynomial_expression_bound_map_of_monomials B γ s) ∧ 0 ≤ matrix_family_bilinear_form y (hyp B γ s)
variable {B} {y y' : M.F}
theorem algebraic_coordinates_of_independence (h : B.independence_condition y) : AlgebraicCoordinateData B γ y := fun s =>
  ⟨((h.frame_vanishing_and_independence hγ).1 _ (basis_add_smul_ne_zero s)).ge, ((h.frame_vanishing_and_independence hγ).2.1 _ (projective_point_condition_2 s)).ge⟩
include hγ' in
theorem algebraic_coordinates_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : AlgebraicCoordinateData B γ' (polynomial_expression_bound_map_of_monomials B γ s) := fun t =>
  ⟨(hyperbolic_pairings_eq_zero B hγ hγ' h0 s t).1.ge, (hyperbolic_pairings_eq_zero B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem AlgebraicCoordinateData.box (h : AlgebraicCoordinateData B γ y) (h' : AlgebraicCoordinateData B γ y') : AlgebraicCoordinateData B γ (y ⊞₂ y') := fun s => by
  simp only [matrix_family_pairing_comm (y ⊞₂ y')]
  exact ⟨bilinear_form_nonneg_add (matrix_family_pairing_comm y _ ▸ (h s).1) (matrix_family_pairing_comm y' _ ▸ (h' s).1),
    bilinear_form_nonneg_add (matrix_family_pairing_comm y _ ▸ (h s).2) (matrix_family_pairing_comm y' _ ▸ (h' s).2)⟩
theorem AlgebraicCoordinateData.homogeneous_elimination_transforms (h : AlgebraicCoordinateData B γ y) : HomogeneousEliminationData (V B γ) (V' B γ) y := by
  have pair := pair_decomposition_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine elimination_data_of_nonneg (compatible_vector_covector_pair B hγ) ?_ ?_
  · rw [pair.1]; exact bilinear_form_nonneg_add (h _).1 (h _).1
  · rw [pair.2]; exact bilinear_form_nonneg_add (h _).2 (h _).2
theorem AlgebraicCoordinateData.elimination_of_distinct_indices (h : AlgebraicCoordinateData B γ y) (hst : t ≠ s) : HomogeneousEliminationData (polynomial_expression_bound_map_of_monomials B γ s) (hyp B γ t) y :=
  elimination_data_of_nonneg (B.adj_100 hγ (projective_point_condition_2 t) (projective_functional_ne_zero_1 hst)) (h s).1 (h t).2
theorem AlgebraicCoordinateData.change_modulus_compatibility (h : AlgebraicCoordinateData B γ y) (hst : s ≠ t) : Mri_100.weighted_witt_matrix_condition (change_box_modulus B γ s) (change_box_modulus B γ t) y := by
  have pos : ∀ u, 0 ≤ matrix_family_bilinear_form y (change_box_modulus B γ u) := fun u => by
    rw [change_box_modulus, matrix_family_bilinear_form_smul_right]
    exact mul_nonneg (NNReal.coe_nonneg _) (bilinear_form_nonneg_add (h u).1 (h u).2)
  exact ((compatible_pair_change_modulus B hγ hst).filtration_split_iff y).2 (elimination_data_of_nonneg (compatible_pair_change_modulus B hγ hst) (pos s) (pos t))

theorem measure_structure_of_indicator {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    CompatibleProjectiveFiltrations p fun v => change_box_modulus B γ (Function.invFun (exists_intermediate_field_with_indep_generators p) v) where
  adj_100 s s' h := by simpa only [inv_fun_apply_projective_lift] using compatible_pair_change_modulus B hγ h
  place_outside s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.indicator_weight_condition I ⟨γ, hγ⟩ (congrFun hI)).prime_power_modulus_comparison B.mass T card s
    simp only [inv_fun_apply_projective_lift, affine_equation_factorization B hγ]
    rw [measure_hom_of_singleton_bounds, ← three]
    congr 2
    ext v
    simp [T, exists_intermediate_field_with_indep_generators]
theorem AlgebraicCoordinateData.frame_representative_modulus_identity (h : AlgebraicCoordinateData B γ y) : filtration_family_condition (fun v => change_box_modulus B γ (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) y := by
  have h₀ : ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = exists_intermediate_field_with_indep_generators p (0 : ZMod p) := by simp [exists_intermediate_field_with_indep_generators]
  have h₁ : ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = exists_intermediate_field_with_indep_generators p (1 : ZMod p) := by simp [exists_intermediate_field_with_indep_generators]
  have h₂ : (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) = exists_intermediate_field_with_indep_generators p OnePoint.infty := by simp [exists_intermediate_field_with_indep_generators]
  simp only [filtration_family_condition, h₀, h₁]
  rw [h₂]
  simp only [inv_fun_apply_projective_lift]
  exact ⟨h.change_modulus_compatibility hγ (by simp), h.change_modulus_compatibility hγ (by simp), h.change_modulus_compatibility hγ (by simp)⟩

omit hγ in
theorem add_smul_right_comm {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hy : HomogeneousEliminationData n n' y) (hy' : HomogeneousEliminationData n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [binary_sum_comm _ y', binary_sum_comm y y', HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 hn c) (hy'.bilinear_rat_smul_left c) (hy.bilinear_rat_smul_left c)]

theorem real_place_factor_translate_1 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, AlgebraicCoordinateData B γ (y v)) (s) :
    real_place_factor p N (fun v => ω • polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v) s =
      ((N.card * ω - projective_set_weight N ω) / 2) • V B γ ⊞₂ projective_set_weight N ω • polynomial_expression_bound_map_of_monomials B γ (exists_scaled_comparison_maps N ω s) ⊞₂ real_place_factor p N y s := by
  have o := compatible_vector_covector_pair B hγ
  have h_loc_10895 := fun v => (homogeneous_elimination_transforms B hγ hγ v).1
  have eventually_residue_span_bound := fun v wed_100 => (hy v wed_100).homogeneous_elimination_transforms hγ
  have split : ∀ (c : ℝ≥0) v, c • polynomial_expression_bound_map_of_monomials B γ v = c • change_box_modulus B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (change_box_add_half B hγ v).1, smul_metric_cone_box, ← mul_smul, mul_one_div]
  have filtration_pair_component : ∀ v ∈ N, ω • polynomial_expression_bound_map_of_monomials B γ v ⊞₂ y v = ω • change_box_modulus B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v wed_100 => by
    rw [split, add_smul_right_comm o ((h_loc_10895 v).smul ω) (eventually_residue_span_bound v wed_100)]
  have S : real_place_factor p N (fun v => ω • change_box_modulus B γ v ⊞₂ y v) s = projective_set_weight N ω • change_box_modulus B γ (exists_scaled_comparison_maps N ω s) ⊞₂ real_place_factor p N y s := by
    have := projective_filtration_weight_bound p (pairing_singleton_eq_integral B) (measure_structure_of_indicator hγ hI) N (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      (fun v wed_100 => by simpa using (hy v wed_100).frame_representative_modulus_identity hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [inv_fun_apply_projective_lift, real_place_factor] using this
  have weights : projective_set_weight N ω / 2 + (N.card * ω - projective_set_weight N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using projective_weight_sum_le_sum_1 N fun _ => ω), mul_div_assoc]
  rw [real_place_factor_congr_1 N s filtration_pair_component, real_place_factor_translate N s o fun v wed_100 => HomogeneousEliminationData.box o ((h_loc_10895 v).smul ω) (eventually_residue_span_bound v wed_100), S,
    ← add_smul_right_comm o ((h_loc_10895 _).smul _) (homogeneous_elimination_real_place N s o eventually_residue_span_bound), split, binary_sum_comm (_ • V B γ), add_smul_add_smul_same, weights]

end Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1
