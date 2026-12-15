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

private lemma bilinear_form_add_smul_right (V x : M.F) (s : ℝ≥0) : matrix_family_bilinear_form V (x ⊞₂ s • V) = matrix_family_bilinear_form V x + s * isi_100 V ^ 2 := by
  have e := congrArg (fun z => isi_100 z ^ 2) (Mri_100.block_add_smul_1 x V s 1)
  simp only [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, mul_pow] at e
  push_cast at e
  nlinarith [matrix_family_pairing_comm V x, matrix_family_pairing_comm V (x ⊞₂ s • V)]

private lemma pairing_smul_add_split (x x' : M.F) (a c : ℝ≥0) :
    matrix_family_bilinear_form x' (a • x ⊞₂ c • x) = matrix_family_bilinear_form x' (a • x) + matrix_family_bilinear_form x' (c • x) := by
  rw [smul_add_smul_same, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]; push_cast; ring

private lemma weighted_matrix_compatibility_1 {Ξ h_arg_3910 : M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N}
    {V : N.F} (transfer_invariant_valuation_predicate : Fin_101.CompatibleMeasureSubspaces d Ξ V) {y y' : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y)
    (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y') :
    dist (d.adjoint_sub_eq_smul_imaginary_unit y) (d.adjoint_sub_eq_smul_imaginary_unit y') = dist y y' ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit y) (d.adjoint_sub_eq_smul_imaginary_unit y') = matrix_family_bilinear_form y y' := by
  have hr := transfer_invariant_valuation_predicate.germ_rigidity_of_local_constancy (h_loc_23822.pairing_add_of_complementary hy hy')
  refine ⟨hr, ?_⟩
  have h1 := dist_sq_eq_symm_integral (d.adjoint_sub_eq_smul_imaginary_unit y) (d.adjoint_sub_eq_smul_imaginary_unit y')
  have h2 := dist_sq_eq_symm_integral y y'
  rw [d.integral_test_invariant_2, d.integral_test_invariant_2, hr] at h1
  linarith

private lemma pairing_add_smul_right {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (t : ℝ≥0) :
    matrix_family_bilinear_form u (u' ⊞₂ t • V) = matrix_family_bilinear_form u u' + t * matrix_family_bilinear_form u V := by
  have ht : matrix_family_bilinear_form (t • V) (u ⊞₂ u') = matrix_family_bilinear_form (t • V) u + matrix_family_bilinear_form (t • V) u' := by simp [bilinear_form_smul_left, h]; ring
  have hd := SubmoduleEstimates.quadrilateral_distance_inequality
    (by rw [SubmoduleEstimates.mid_add_right ht]; exact dist_add_right_1 _ _)
    (by rw [dist_comm]; exact dist_add_right_1 u' (t • V)) (dist_add_right_1 u (t • V))
  rw [dist_sq_eq_symm_integral u u', dist_sq_eq_symm_integral u (u' ⊞₂ t • V), dist_sq_eq_symm_integral u' (u ⊞₂ t • V),
    norm_add_sq_1, norm_add_sq_1] at hd
  linarith [pairing_box_add_of_opposite u u' (t • V), pairing_box_add_of_opposite u' u (t • V), matrix_family_pairing_comm u' u, matrix_family_bilinear_form_smul_right t u V]

private lemma add_assoc_smul_of_compatible {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : matrix_family_bilinear_form u (u' ⊞₂ t • V) = matrix_family_bilinear_form u u' + matrix_family_bilinear_form u (t • V) := by
    rw [pairing_add_smul_right h t, matrix_family_bilinear_form_smul_right]
  have hT : matrix_family_bilinear_form (u ⊞₂ u') (t • V) = matrix_family_bilinear_form u (t • V) + matrix_family_bilinear_form u' (t • V) := by
    rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ V, h, matrix_family_pairing_comm V u, matrix_family_pairing_comm V u']
    ring
  have n1 := norm_add_sq_1 (u ⊞₂ u') (t • V)
  have power_growth_estimate_of_le_pow := norm_add_sq_1 u (u' ⊞₂ t • V)
  have hw : isi_100 ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = isi_100 (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [norm_add_sq_1 u u', norm_add_sq_1 u' (t • V)]
  refine add_of_eventual_residue_model ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [pairing_box_add_of_opposite u (u ⊞₂ u') (t • V), pairing_box_add_of_opposite u u u', pairing_box_add_of_opposite (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    pairing_box_add_of_opposite (u' ⊞₂ t • V) u u', pairing_box_add_of_opposite u' u' (t • V), pairing_box_add_of_opposite (t • V) u' (t • V), pairing_self_eq_norm_sq u,
    matrix_family_pairing_comm ((u ⊞₂ u') ⊞₂ t • V) u, matrix_family_pairing_comm ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    matrix_family_pairing_comm (u' ⊞₂ t • V) u, matrix_family_pairing_comm (u' ⊞₂ t • V) u', matrix_family_pairing_comm (u' ⊞₂ t • V) (t • V),
    matrix_family_pairing_comm (t • V) u', pairing_self_eq_norm_sq u', pairing_self_eq_norm_sq (t • V), norm_add_sq_1 u u', norm_add_sq_1 u' (t • V)]

private lemma pairing_add_smul_bound {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (t : ℝ≥0) :
    matrix_family_bilinear_form V (u ⊞₂ (u' ⊞₂ t • V)) = matrix_family_bilinear_form V u + matrix_family_bilinear_form V (u' ⊞₂ t • V) := by
  rw [← add_assoc_smul_of_compatible h t, bilinear_form_add_smul_right, bilinear_form_add_smul_right, h]; ring

private lemma add_smul_add_smul_2 {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : matrix_family_bilinear_form V (u' ⊞₂ u) = matrix_family_bilinear_form V u' + matrix_family_bilinear_form V u := by rw [binary_sum_comm, h, add_comm]
  have h'' : matrix_family_bilinear_form V ((u ⊞₂ s • V) ⊞₂ u') = matrix_family_bilinear_form V (u ⊞₂ s • V) + matrix_family_bilinear_form V u' := by
    rw [binary_sum_comm, add_comm]; exact pairing_add_smul_bound h' s
  rw [← add_assoc_smul_of_compatible h'' t, binary_sum_comm (u ⊞₂ s • V) u', ← add_assoc_smul_of_compatible h' s,
    binary_sum_comm u' u, Mri_100.block_add_smul_1]

private lemma bilinear_form_translate {V u u' : M.F} (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (s t : ℝ≥0) :
    matrix_family_bilinear_form (u ⊞₂ s • V) (u' ⊞₂ t • V) = matrix_family_bilinear_form u u' + t * matrix_family_bilinear_form u V + s * matrix_family_bilinear_form u' V + s * t * isi_100 V ^ 2 := by
  have hy : matrix_family_bilinear_form V ((u' ⊞₂ t • V) ⊞₂ u) = matrix_family_bilinear_form V (u' ⊞₂ t • V) + matrix_family_bilinear_form V u := by
    rw [binary_sum_comm, add_comm, pairing_add_smul_bound h]
  rw [matrix_family_pairing_comm, pairing_add_smul_right hy s, matrix_family_pairing_comm _ u, pairing_add_smul_right h t,
    matrix_family_pairing_comm (u' ⊞₂ t • V) V, bilinear_form_add_smul_right V u' t, matrix_family_pairing_comm V u']
  ring

private lemma valuation_matrix_add_smul (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [add_smul_add_smul_2 (pairing_smul_add_split x x' a c), smul_add_smul_same]

private lemma residue_independence_pairing (x x' : M.F) (a b c d : ℝ≥0) : matrix_family_bilinear_form (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * isi_100 x ^ 2 + (a * d + b * c) * matrix_family_bilinear_form x x' + b * d * isi_100 x' ^ 2 := by
  rw [bilinear_form_translate (pairing_smul_add_split x x' a c), bilinear_form_smul_invariant, bilinear_form_smul_left, bilinear_form_smul_left, pairing_self_eq_norm_sq]; ring

theorem germ_rigidity_of_local_constancy (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := Fin_101.dist_common_ray_translation h t

theorem ray_translations_add (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := add_smul_add_smul_2 h s t

theorem pair_measure_translate (V u u' : M.F) (h : matrix_family_bilinear_form V (u ⊞₂ u') = matrix_family_bilinear_form V u + matrix_family_bilinear_form V u') :
    pair_measure_1 (u ⊞₂ V) (u' ⊞₂ V) = pair_measure_1 u u' := by
  obtain ⟨N, d, V', hg⟩ := Fin_101.exists_compatible_measure_subspaces M V
  have key {x y : M.F} (e : matrix_family_bilinear_form V (x ⊞₂ y) = matrix_family_bilinear_form V x + matrix_family_bilinear_form V y) :
      Mri_100.theta_add_two_smul (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = Mri_100.theta_add_two_smul x y := by
    refine Mri_100.transfer_map_add _ _ _ (le_of_eq ?_)
    change matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) = matrix_family_bilinear_form x y
    simp only [matrix_family_bilinear_form, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2, hg.germ_rigidity_of_local_constancy e]
  have e2 : matrix_family_bilinear_form V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      matrix_family_bilinear_form V (u ⊞₂ (1 : ℝ≥0) • V) + matrix_family_bilinear_form V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [add_smul_add_smul_2 h, bilinear_form_add_smul_right, bilinear_form_add_smul_right,
      bilinear_form_add_smul_right, h]; push_cast; ring
  unfold pair_measure_1
  rw [← one_smul ℝ≥0 V, ← key e2, hg.adjoint_combination, hg.adjoint_combination, one_smul,
    SubmoduleEstimates.theta_differences_translate_eq hg.adj_100 (hg.the_104 u) (hg.the_104 u'), key h]

theorem add_smul_add_smul_same (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  Mri_100.block_add_smul_1 x V s t

theorem dist_add_le_on_compact {𝒦 h_arg_13369 : Set M.F} (h_loc_5357 : BoxCone 𝒦) (h_arg_3834 : BoxCone h_arg_13369)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ h_arg_13369, matrix_family_bilinear_form x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_arg_13369) (hy' : y' ∈ h_arg_13369) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨SubmoduleEstimates.dist_add_sq_eq h_loc_5357 h_arg_3834 h hx hx' hy hy', SubmoduleEstimates.bilinear_form_block_sum h_loc_5357 h_arg_3834 h hx hx' hy hy',
    SubmoduleEstimates.add_interchange_on_symmetric_set h_loc_5357 h_arg_3834 h hx hx' hy hy'⟩

theorem additive_pairing_cone_pair (x x' : M.F) : AdditivePairingCone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [box_zero_eq_top]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, smul_metric_cone_box, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', valuation_matrix_add_smul]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [valuation_matrix_add_smul, residue_independence_pairing, residue_independence_pairing, residue_independence_pairing]; push_cast; ring

theorem bilinear_form_combination_eq_zero {u x x' : M.F} (h : matrix_family_bilinear_form u x = 0) (h' : matrix_family_bilinear_form u x' = 0)
    (h'' : matrix_family_bilinear_form u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : matrix_family_bilinear_form u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ matrix_family_bilinear_form u (c • x ⊞₂ d • x') :=
    (by simp [matrix_family_bilinear_form_smul_right, h, h'] : (0 : ℝ) = _).trans_le (pairing_box_add_of_opposite u _ _)
  have e := valuation_matrix_add_smul x x' a b b a
  rw [add_comm b a, ← smul_metric_cone_box] at e
  have up := pairing_box_add_of_opposite u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, matrix_family_bilinear_form_smul_right] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem weighted_dist_eq_dist_map {N : Fin_101.{0} K} {d : Fin_101.MeasurePreservingSubmoduleMap M N} {Ξ : M.F} {h_arg_3910 : N.F}
    (h : Fin_101.CompatibleMeasureSubspaces d Ξ h_arg_3910) (x y : M.F) : weighted_pairing Ξ x y = dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y) := by
  rw [h.dist_eq_inf_common_translates]; rfl

private theorem weighted_pairing_le_shift_dist (Ξ x y : M.F) (t : ℝ≥0) :
    weighted_pairing Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem tendsto_dist_weighted_pairing (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (weighted_pairing Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_parallel_rays Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem matrix_weight_nonneg (Ξ x y : M.F) : 0 ≤ weighted_pairing Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem projected_distance_le_dist (Ξ x y : M.F) : weighted_pairing Ξ x y ≤ dist x y := by
  simpa [MetricCone.zero_smul', MetricCone.box_zero_eq_top] using weighted_pairing_le_shift_dist Ξ x y 0

theorem weighted_pairing_comm (Ξ x y : M.F) : weighted_pairing Ξ x y = weighted_pairing Ξ y x := by simp only [weighted_pairing, dist_comm]

theorem weighted_dist_triangle (Ξ x y z : M.F) : weighted_pairing Ξ x z ≤ weighted_pairing Ξ x y + weighted_pairing Ξ y z := by
  obtain ⟨_, _, _, g⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  simpa only [weighted_dist_eq_dist_map g] using dist_triangle _ _ _

theorem weighted_pairing_smul (Ξ x y : M.F) (c : ℝ≥0) : weighted_pairing Ξ (c • x) (c • y) = c * weighted_pairing Ξ x y := by
  obtain ⟨_, d, _, g⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  simp only [weighted_dist_eq_dist_map g, d.action_smul, MetricCone.dist_smul_smul_1]

theorem zero_corner_bounds_of_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : SquareCornerBounds Ξ x y :=
  le_antisymm (by simpa [h] using weighted_pairing_le_shift_dist Ξ x y t) (matrix_weight_nonneg Ξ x y)

theorem SquareCornerBounds.exists_computable_theta_level {Ξ x y : M.F} (h : SquareCornerBounds Ξ x y) :
    x.exists_computable_theta_level = y.exists_computable_theta_level ∧ isi_100 x = isi_100 y ∧ matrix_family_bilinear_form Ξ x = matrix_family_bilinear_form Ξ y := by
  obtain ⟨N, d, h_arg_3910, hg⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have h_loc_2669 : d.adjoint_sub_eq_smul_imaginary_unit x = d.adjoint_sub_eq_smul_imaginary_unit y := dist_eq_zero.mp ((weighted_dist_eq_dist_map hg x y).symm.trans h)
  refine ⟨by rw [← d.adjoint_preserves_theta_level x, ← d.adjoint_preserves_theta_level y, h_loc_2669],
    by rw [← d.integral_test_invariant_2 x, ← d.integral_test_invariant_2 y, h_loc_2669], ?_⟩
  rw [MetricCone.matrix_family_pairing_comm, ← hg.independent_sum_matrix_estimate x, h_loc_2669, hg.independent_sum_matrix_estimate y, MetricCone.matrix_family_pairing_comm]

theorem square_corner_zero_iff_eq {x y : M.F} : SquareCornerBounds 0 x y ↔ x = y := by
  simp only [SquareCornerBounds, weighted_pairing, MetricCone.smul_zero_1, MetricCone.box_zero_eq_top, ciInf_const, dist_eq_zero]

section reindexed_fiber_set

variable {Ξ h_arg_3910 : M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910)

include h_loc_23822

theorem weighted_pairing_eq_dist_1 {y y' : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y') :
    weighted_pairing Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  exact (weighted_dist_eq_dist_map transfer_invariant_valuation_predicate y y').trans (weighted_matrix_compatibility_1 h_loc_23822 transfer_invariant_valuation_predicate hy hy').1

theorem bilinear_pairing_le_of_weighted {x y u : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hu : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 u) :
    matrix_family_bilinear_form x u ≤ matrix_family_bilinear_form y u + weighted_pairing Ξ x y * isi_100 u := by
  obtain ⟨N, d, V, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have h := pairing_sub_le_dist_mul_norm (d.adjoint_sub_eq_smul_imaginary_unit u) (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y)
  rw [matrix_family_pairing_comm (d.adjoint_sub_eq_smul_imaginary_unit u), matrix_family_pairing_comm (d.adjoint_sub_eq_smul_imaginary_unit u), d.integral_test_invariant_2, ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate,
    (weighted_matrix_compatibility_1 h_loc_23822 transfer_invariant_valuation_predicate hy hu).2] at h
  nlinarith [d.bilinear_le_adjoint_transform x u]

theorem bilinear_le_of_corner_bounds {x x' y y' : M.F} (hy : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) (hy' : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y')
    (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ x' y') :
    matrix_family_bilinear_form x x' ≤ matrix_family_bilinear_form y y' ∧ (matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' → SquareCornerBounds Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have ex := dist_eq_zero.1 ((weighted_dist_eq_dist_map transfer_invariant_valuation_predicate x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((weighted_dist_eq_dist_map transfer_invariant_valuation_predicate x' y').symm.trans h')
  have hk := (weighted_matrix_compatibility_1 h_loc_23822 transfer_invariant_valuation_predicate hy hy').2
  have hp : matrix_family_bilinear_form x x' ≤ matrix_family_bilinear_form y y' := by simpa [ex, ex', hk] using d.bilinear_le_adjoint_transform x x'
  refine ⟨hp, fun has_independent_restrictions => (weighted_dist_eq_dist_map transfer_invariant_valuation_predicate _ _).trans ?_⟩
  rw [d.shadow_map_add_pair (by rw [ex, ex', hk]; exact le_antisymm has_independent_restrictions hp), d.shadow_map_add_pair hk, ex, ex', dist_self]

theorem squared_average_norm_le {x y : ℕ → M.F} (hy : ∀ i, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y i))
    (h : ∀ i, SquareCornerBounds Ξ (x i) (y i)) (N : ℕ) :
    isi_100 (disjoint_average_norm_dist_bounds x N) ^ 2 + weighted_pairing Ξ (disjoint_average_norm_dist_bounds x N) (disjoint_average_norm_dist_bounds y N) ^ 2 ≤ isi_100 (disjoint_average_norm_dist_bounds y N) ^ 2 := by
  obtain ⟨N', d, V', transfer_invariant_valuation_predicate⟩ := Fin_101.exists_compatible_measure_subspaces M Ξ
  have e i : d.adjoint_sub_eq_smul_imaginary_unit (x i) = d.adjoint_sub_eq_smul_imaginary_unit (y i) := dist_eq_zero.1 ((weighted_dist_eq_dist_map transfer_invariant_valuation_predicate _ _).symm.trans (h i))
  have hm : d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds y N) = disjoint_average_norm_dist_bounds (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) N :=
    map_average_bounds h_loc_23822.exists_common_compatible_element
      (fun u hu u' hu' => (weighted_dist_eq_dist_map transfer_invariant_valuation_predicate u u').symm.trans (weighted_pairing_eq_dist_1 h_loc_23822 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := barycenter_variance_le (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds x N)) (d.adjoint_sub_eq_smul_imaginary_unit (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (disjoint_average_norm_dist_bounds x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate]
    exact pow_le_pow_left₀ (matrix_weight_nonneg _ _ _) (projected_distance_le_dist _ _ _) 2
  have variable_degree_and_coeff_le := (average_pairing_and_variance x N).2.1
  have auxiliary_polynomial_substitution_1 := (average_pairing_and_variance (fun i => d.adjoint_sub_eq_smul_imaginary_unit (y i)) N).2.1
  simp only [← e, d.integral_test_invariant_2] at auxiliary_polynomial_substitution_1
  simp only [e] at auxiliary_polynomial_substitution_1
  rw [← disjoint_average_norm_dist_bounds, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, auxiliary_polynomial_substitution_1, ← hm,
    ← weighted_dist_eq_dist_map transfer_invariant_valuation_predicate, d.integral_test_invariant_2] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end reindexed_fiber_set

theorem square_corner_weight_compatibility {Ξ V V₁ V₂ x x' : M.F} (h : SquareCornerBounds Ξ x x') (o₁ : Mri_100.compatible_ring_filtrations V V₁)
    (o₂ : Mri_100.compatible_ring_filtrations V V₂) (k₁ : Mri_100.weighted_witt_matrix_condition V V₁ x) (k₁' : Mri_100.weighted_witt_matrix_condition V V₁ Ξ) (k₂ : Mri_100.weighted_witt_matrix_condition V V₂ x')
    (k₂' : Mri_100.weighted_witt_matrix_condition V V₂ Ξ) : SquareCornerBounds (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, Mri_100.compatible_ring_filtrations V W → Mri_100.weighted_witt_matrix_condition V W z → Mri_100.weighted_witt_matrix_condition V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz h_loc_23822 t => by
    rw [smul_metric_cone_box]
    exact ((o.smul t).independent_sum_assoc (o.weighted_matrix_condition_smul_1 hz t) (o.weighted_matrix_condition_smul_1 (o.weighted_matrix_condition_smul_2 h_loc_23822 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : weighted_pairing Ξ x x' = 0)) (matrix_weight_nonneg _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using dist_translate_scaled_sum (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem compatible_pair_matrix_comparison {a b b' : M.F} (h : Mri_100.compatible_ring_filtrations a b) (h' : Mri_100.compatible_ring_filtrations a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, Mri_100.weighted_witt_matrix_condition a b (x i) ∧ Mri_100.weighted_witt_matrix_condition a b' (x i))
    (hy : ∀ k, Mri_100.weighted_witt_matrix_condition a b (y k) ∧ Mri_100.weighted_witt_matrix_condition a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    Fin_101.eta_100 (M := M) ((⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, int_102.Sub.homogeneous_gradient_estimate (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    Fin_101.eta_100 (M := M) ((⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, int_102.Sub.homogeneous_gradient_estimate (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  SubmoduleEstimates.compatible_pair_matrix_comparison h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end Ari_102.PrimeLocalAnalysis
