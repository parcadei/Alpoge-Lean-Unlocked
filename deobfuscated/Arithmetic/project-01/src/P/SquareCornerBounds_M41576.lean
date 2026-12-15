module

public import P.DisjointAverageNormDistBounds_M28661
import P.CompleteFiltrationOfLocalConstancy_M96634
import P.ExistsBoundedIntegralRealization_M33384
import P.NormKroneckerEqMul_M72247
import P.NormSqAddOfOrthogonalEq_M39748
import P.DimensionSubInf_M98153
import P.AnalyticDirectionalEstimate_M46753

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def weighted_pairing (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def SquareCornerBounds (Ξ x y : M.F) : Prop := weighted_pairing Ξ x y = 0
def pair_measure_1 (x y : M.F) : Measure ℝ := (Mri_100.theta_add_two_smul x y).map fun q => q.1 - q.2

theorem germ_rigidity_of_local_constancy (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := Fin_101.dist_common_ray_translation h t
private theorem projection_preserves_pairing {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {u u' : M.F}
    (e : dist (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit u') = dist u u') : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit u') = matrix_family_bilinear_form u u' := by
  rw [matrix_family_bilinear_form, matrix_family_bilinear_form, e, d.integral_test_invariant_2, d.integral_test_invariant_2]
private theorem projected_pairing_expansion {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {V : M.F} {V' : N.F} (transfer_invariant_valuation_predicate : Fin_101.CompatibleMeasureSubspaces d V V')
    (u u' : M.F) (t : ℝ≥0) : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit (u' ⊞₂ t • V)) = matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit u') + t * matrix_family_bilinear_form u V := by
  rw [transfer_invariant_valuation_predicate.adjoint_combination, transfer_invariant_valuation_predicate.adj_100.pairing_affine_combination (transfer_invariant_valuation_predicate.the_104 u') (transfer_invariant_valuation_predicate.the_104 u), transfer_invariant_valuation_predicate.independent_sum_matrix_estimate]
private theorem local_test_le_bilinear_form_sub (u V : M.F) (s : ℝ≥0) : matrix_family_bilinear_form (u ⊞₂ s • V) V = matrix_family_bilinear_form u V + s * isi_100 V ^ 2 := by
  obtain ⟨N, d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M V
  rw [← transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, matrix_family_pairing_comm, projected_pairing_expansion transfer_invariant_valuation_predicate, matrix_family_pairing_comm, transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, pairing_self_eq_norm_sq]
private theorem bilinear_form_expansion {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (s t : ℝ≥0) :
    matrix_family_bilinear_form (u ⊞₂ s • V) (u' ⊞₂ t • V) = matrix_family_bilinear_form u u' + t * matrix_family_bilinear_form u V + s * matrix_family_bilinear_form u' V + s * t * isi_100 V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M V
    refine (d.bilinear_le_adjoint_transform _ _).trans_eq ?_
    rw [projected_pairing_expansion transfer_invariant_valuation_predicate, matrix_family_pairing_comm, projected_pairing_expansion transfer_invariant_valuation_predicate, matrix_family_pairing_comm, projection_preserves_pairing (transfer_invariant_valuation_predicate.germ_rigidity_of_local_constancy h), local_test_le_bilinear_form_sub]
    ring
  · refine le_of_eq_of_le ?_ (SubmoduleEstimates.bilinear_form_add_cancel u (s • V) u' (t • V))
    rw [matrix_family_bilinear_form_smul_right, bilinear_form_smul_left, bilinear_form_smul_invariant, pairing_self_eq_norm_sq, matrix_family_pairing_comm V u']
    ring
theorem ray_translations_add (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : isi_100 ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = isi_100 ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [norm_add_sq_1, bilinear_form_expansion h, matrix_family_bilinear_form_smul_right, gauss_valuation_smul, matrix_family_pairing_comm _ V, h, NNReal.coe_add]
    ring
  refine (add_of_eventual_residue_model ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 sq).ge ?_).symm
  have h₁ := SubmoduleEstimates.bilinear_form_add_cancel (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := SubmoduleEstimates.bilinear_form_add_cancel (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := pairing_box_add_of_opposite u u u'
  have h₄ := pairing_box_add_of_opposite u' u u'
  rw [pairing_self_eq_norm_sq, matrix_family_pairing_comm _ (_ ⊞₂ _)] at h₃ h₄
  rw [matrix_family_pairing_comm u' u] at h₄
  rw [sq]
  simp only [norm_add_sq_1, matrix_family_bilinear_form_smul_right, bilinear_form_smul_left, pairing_self_eq_norm_sq, gauss_valuation_smul, matrix_family_pairing_comm _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem pair_measure_translate (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    pair_measure_1 (u ⊞₂ V) (u' ⊞₂ V) = pair_measure_1 u u' := by
  obtain ⟨N, d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M V
  have law : ∀ x y : M.F, dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = dist x y → Mri_100.theta_add_two_smul x y = Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) :=
    fun x y e => (Mri_100.transfer_map_add _ _ _ (projection_preserves_pairing e).le).symm
  have box : ∀ x, d.adjoint_sub_eq_smul_imaginary_unit (x ⊞₂ V) = d.adjoint_sub_eq_smul_imaginary_unit x ⊞₂ d.adjoint_sub_eq_smul_imaginary_unit V := fun x => d.shadow_map_add_pair (transfer_invariant_valuation_predicate.independent_sum_matrix_estimate x)
  have e : dist (d.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ V)) (d.adjoint_sub_eq_smul_imaginary_unit (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, transfer_invariant_valuation_predicate.adj_100.dist_translate_scaled_sum (transfer_invariant_valuation_predicate.the_104 u) (transfer_invariant_valuation_predicate.the_104 u'), transfer_invariant_valuation_predicate.germ_rigidity_of_local_constancy h, ← germ_rigidity_of_local_constancy V u u' h 1, one_smul]
  rw [pair_measure_1, pair_measure_1, law _ _ e, law _ _ (transfer_invariant_valuation_predicate.germ_rigidity_of_local_constancy h), box, box]
  exact SubmoduleEstimates.theta_differences_translate_eq transfer_invariant_valuation_predicate.adj_100 (transfer_invariant_valuation_predicate.the_104 u) (transfer_invariant_valuation_predicate.the_104 u')
theorem add_smul_add_smul_same (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  Mri_100.block_add_smul_1 x V s t
theorem dist_add_le_on_compact {𝒦 h_arg_13369 : Set M.F} (h_loc_5357 : BoxCone 𝒦) (h_arg_3834 : BoxCone h_arg_13369) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_arg_13369, matrix_family_bilinear_form x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨SubmoduleEstimates.dist_add_sq_eq h_loc_5357 h_arg_3834 h hx hx' hy hy', SubmoduleEstimates.bilinear_form_block_sum h_loc_5357 h_arg_3834 h hx hx' hy hy', SubmoduleEstimates.add_interchange_on_symmetric_set h_loc_5357 h_arg_3834 h hx hx' hy hy'⟩
private theorem bilinear_form_add_smul_1 (x x' : M.F) (a c : ℝ≥0) :
    matrix_family_bilinear_form x' (a • x ⊞₂ c • x) = matrix_family_bilinear_form x' (a • x) + matrix_family_bilinear_form x' (c • x) := by
  simp only [smul_add_smul_same, matrix_family_bilinear_form_smul_right, NNReal.coe_add, add_mul]
private theorem add_linear_combinations (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [ray_translations_add x' _ _ (bilinear_form_add_smul_1 x x' a c), smul_add_smul_same]
theorem additive_pairing_cone_pair (x x' : M.F) : AdditivePairingCone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [smul_metric_cone_box, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, add_linear_combinations x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [add_linear_combinations, bilinear_form_expansion (bilinear_form_add_smul_1 x x' _ _), bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, NNReal.coe_add]
    ring
theorem bilinear_form_combination_eq_zero {u x x' : M.F} (h : matrix_family_bilinear_form u x = 0) (h' : matrix_family_bilinear_form u x' = 0) (h'' : matrix_family_bilinear_form u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    matrix_family_bilinear_form u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ matrix_family_bilinear_form u (c • x ⊞₂ d • x') := fun c d => by
    simpa [matrix_family_bilinear_form_smul_right, h, h'] using pairing_box_add_of_opposite u (c • x) (d • x')
  have sum := pairing_box_add_of_opposite u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [add_linear_combinations, add_comm b a, ← smul_metric_cone_box, matrix_family_bilinear_form_smul_right] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem weighted_dist_eq_dist_map {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {Ξ : M.F} {h_arg_3910 : N.F} (h : Fin_101.CompatibleMeasureSubspaces d Ξ h_arg_3910) (x y : M.F) :
    weighted_pairing Ξ x y = dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) := (h.dist_eq_inf_common_translates x y).symm
private theorem weighted_pairing_le_translated_dist (Ξ x y : M.F) (t : ℝ≥0) : weighted_pairing Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendsto_dist_weighted_pairing (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (weighted_pairing Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_parallel_rays Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem matrix_weight_nonneg (Ξ x y : M.F) : 0 ≤ weighted_pairing Ξ x y := le_ciInf fun _ => dist_nonneg
theorem projected_distance_le_dist (Ξ x y : M.F) : weighted_pairing Ξ x y ≤ dist x y := by simpa using weighted_pairing_le_translated_dist Ξ x y 0
theorem weighted_pairing_comm (Ξ x y : M.F) : weighted_pairing Ξ x y = weighted_pairing Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem weighted_dist_triangle (Ξ x y z : M.F) : weighted_pairing Ξ x z ≤ weighted_pairing Ξ x y + weighted_pairing Ξ y z := by
  obtain ⟨N, d, h_arg_3910, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  simp only [weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, dist_triangle]
theorem weighted_pairing_smul (Ξ x y : M.F) (c : ℝ≥0) : weighted_pairing Ξ (c • x) (c • y) = c * weighted_pairing Ξ x y := by
  obtain ⟨N, d, h_arg_3910, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  simp only [weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, d.action_smul, MetricCone.dist_smul_smul]
theorem zero_corner_bounds_of_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : SquareCornerBounds Ξ x y :=
  le_antisymm ((weighted_pairing_le_translated_dist Ξ x y t).trans_eq (dist_eq_zero.2 h)) (matrix_weight_nonneg Ξ x y)
private theorem corner_bounds_iff_projection_eq {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {Ξ : M.F} {h_arg_3910 : N.F} (transfer_invariant_valuation_predicate : Fin_101.CompatibleMeasureSubspaces d Ξ h_arg_3910)
    {x y : M.F} : SquareCornerBounds Ξ x y ↔ d.adjoint_sub_eq_smul_imaginary_unit x = d.adjoint_sub_eq_smul_imaginary_unit y := by rw [SquareCornerBounds, weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, dist_eq_zero]
theorem SquareCornerBounds.exists_computable_theta_level {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) : x.exists_computable_theta_level = y.exists_computable_theta_level ∧ isi_100 x = isi_100 y ∧ matrix_family_bilinear_form Ξ x = matrix_family_bilinear_form Ξ y := by
  obtain ⟨N, d, h_arg_3910, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have e := (corner_bounds_iff_projection_eq transfer_invariant_valuation_predicate).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.adjoint_preserves_theta_level, e, d.adjoint_preserves_theta_level]
  · rw [← d.integral_test_invariant_2, e, d.integral_test_invariant_2]
  · rw [matrix_family_pairing_comm, ← transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, e, transfer_invariant_valuation_predicate.independent_sum_matrix_estimate, matrix_family_pairing_comm]
theorem square_corner_zero_iff_eq {x y : M.F} : SquareCornerBounds 0 x y ↔ x = y := by simp [SquareCornerBounds, weighted_pairing]
section reindexed_fiber_set
variable {Ξ h_arg_3910 : M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910)
include h_loc_23822
theorem weighted_pairing_eq_dist_1 {y y' : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y') : weighted_pairing Ξ y y' = dist y y' := by
  simp only [weighted_pairing, (h_loc_23822.smul _).dist_translate_scaled_sum (h_loc_23822.weighted_matrix_condition_smul_1 hy _) (h_loc_23822.weighted_matrix_condition_smul_1 hy' _), ciInf_const]
private theorem adjoint_pairing_identity {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {V' : N.F} (transfer_invariant_valuation_predicate : Fin_101.CompatibleMeasureSubspaces d Ξ V') {y y' : M.F}
    (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y') : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit y) (d.adjoint_sub_eq_smul_imaginary_unit y') = matrix_family_bilinear_form y y' :=
  projection_preserves_pairing ((weighted_dist_eq_dist_map transfer_invariant_valuation_predicate y y').symm.trans (weighted_pairing_eq_dist_1 h_loc_23822 hy hy'))
theorem bilinear_pairing_le_of_weighted {x y u : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hu : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 u) :
    matrix_family_bilinear_form x u ≤ matrix_family_bilinear_form y u + weighted_pairing Ξ x y * isi_100 u := by
  obtain ⟨N, d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have exists_eval_growth_lipschitz := pairing_sub_le_dist_mul_norm (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y)
  rw [adjoint_pairing_identity h_loc_23822 transfer_invariant_valuation_predicate hu hy, d.integral_test_invariant_2, ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, matrix_family_pairing_comm u y] at exists_eval_growth_lipschitz
  linarith [d.bilinear_le_adjoint_transform u x, matrix_family_pairing_comm u x]
theorem bilinear_le_of_corner_bounds {x x' y y' : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y') (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ x' y') :
    matrix_family_bilinear_form x x' ≤ matrix_family_bilinear_form y y' ∧ (matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' → SquareCornerBounds Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  rw [corner_bounds_iff_projection_eq transfer_invariant_valuation_predicate] at h h' ⊢
  have local_derivation_defect_le := adjoint_pairing_identity h_loc_23822 transfer_invariant_valuation_predicate hy hy'
  have e : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit x') = matrix_family_bilinear_form y y' := by rw [h, h', local_derivation_defect_le]
  refine ⟨(d.bilinear_le_adjoint_transform x x').trans_eq e, fun le => ?_⟩
  rw [d.shadow_map_add_pair (le_antisymm (e.trans_le le) (d.bilinear_le_adjoint_transform x x')), d.shadow_map_add_pair local_derivation_defect_le, h, h']
theorem squared_average_norm_le {x y : ℕ → M.F} (hy : ∀ i, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y i)) (h : ∀ i, SquareCornerBounds Ξ (x i) (y i)) (N : ℕ) :
    isi_100 (disjoint_average_norm_dist_bounds x N) ^ 2 + weighted_pairing Ξ (disjoint_average_norm_dist_bounds x N) (disjoint_average_norm_dist_bounds y N) ^ 2 ≤ isi_100 (disjoint_average_norm_dist_bounds y N) ^ 2 := by
  obtain ⟨N', d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have e : ∀ i, d.adjoint_sub_eq_smul_imaginary_unit (x i) = d.adjoint_sub_eq_smul_imaginary_unit (y i) := fun i => (corner_bounds_iff_projection_eq transfer_invariant_valuation_predicate).1 (h i)
  have map : d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds y N) = disjoint_average_norm_dist_bounds (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) N :=
    map_average_bounds h_loc_23822.exists_common_compatible_element (fun u hu u' hu' => (weighted_dist_eq_dist_map transfer_invariant_valuation_predicate u u').symm.trans (weighted_pairing_eq_dist_1 h_loc_23822 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := barycenter_variance_le (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds x N))
  have exists_eval_growth_lipschitz : ∑ i ∈ Finset.range (N + 1), dist (d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds x N)) (d.adjoint_sub_eq_smul_imaginary_unit (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (disjoint_average_norm_dist_bounds x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate]
    exact pow_le_pow_left₀ (matrix_weight_nonneg _ _ _) (projected_distance_le_dist _ _ _) 2
  have hx := (average_pairing_and_variance x N).2.1
  have hy' := (average_pairing_and_variance (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) N).2.1
  simp only [← e, d.integral_test_invariant_2] at hy'
  simp only [e] at hy'
  rw [← disjoint_average_norm_dist_bounds, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate,
    d.integral_test_invariant_2] at var
  linarith [div_le_div_of_nonneg_right exists_eval_growth_lipschitz pos.le]
end reindexed_fiber_set
theorem square_corner_weight_compatibility {Ξ V V₁ V₂ x x' : M.F} (h : SquareCornerBounds Ξ x x') (o₁ : Mri_100.compatible_ring_filtrations V V₁) (o₂ : Mri_100.compatible_ring_filtrations V V₂)
    (k₁ : Mri_100.weighted_witt_matrix_condition V V₁ x) (k₁' : Mri_100.weighted_witt_matrix_condition V V₁ Ξ) (k₂ : Mri_100.weighted_witt_matrix_condition V V₂ x') (k₂' : Mri_100.weighted_witt_matrix_condition V V₂ Ξ) :
    SquareCornerBounds (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (weighted_pairing_le_translated_dist _ x x' t).trans ?_) h) (matrix_weight_nonneg _ _ _)
  rw [smul_metric_cone_box, ← (o₁.smul t).independent_sum_assoc (o₁.weighted_matrix_condition_smul_1 k₁ t) (o₁.weighted_matrix_condition_smul_1 (o₁.weighted_matrix_condition_smul_2 k₁' t) t),
    ← (o₂.smul t).independent_sum_assoc (o₂.weighted_matrix_condition_smul_1 k₂ t) (o₂.weighted_matrix_condition_smul_1 (o₂.weighted_matrix_condition_smul_2 k₂' t) t)]
  simpa using dist_translate_scaled_sum (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem compatible_pair_matrix_comparison {a b b' : M.F} (h : Mri_100.compatible_ring_filtrations a b) (h' : Mri_100.compatible_ring_filtrations a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b' (x i))
    (hy : ∀ k, Mri_100.weighted_witt_matrix_condition a b (y k) ∧ Mri_100.weighted_witt_matrix_condition a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    Fin_101.eta_100 (M := M) ((⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, int_102.Sub.homogeneous_gradient_estimate (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    Fin_101.eta_100 (M := M) ((⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, int_102.Sub.homogeneous_gradient_estimate (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  SubmoduleEstimates.compatible_pair_matrix_comparison h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end Ari_102.PrimeLocalAnalysis
