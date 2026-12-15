module

public import P.ExistsMonicAnnihilatorOfCommute_M18442
public import P.IntegralZeroSetBounds_M96492
public import P.MapPreservesBilinearForm_M69934

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone weighted_atlas_transform int_102 Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def extend_bounded_lie_filtration (L : OnePoint K → BoundedLieFiltration M) (c : ℝ≥0) (s : OnePoint K) : BoundedLieFiltration (energy_gap_le_perturbed_norm_sq M) :=
  map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace (L s) ⊞₂ c • exists_monic_annihilator_of_commute M s

section One
variable (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem weighted_operator_cone_bound (h : s ≠ s') (c : ℝ≥0) (x : BoundedLieFiltration M) :
    HomogeneousEliminationData (c • exists_monic_annihilator_of_commute M s) (c • exists_monic_annihilator_of_commute M s') (map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace x) :=
  HomogeneousEliminationData.bilinear_rat_smul_left (((compatible_pair_of_ne hM h).filtration_split_iff _).1 (weighted_operator_generator_formula hM s s' x)) c

theorem compatible_filtration_pair (h : s ≠ s') (o : Mri_100.compatible_ring_filtrations (L s) (L s')) : Mri_100.compatible_ring_filtrations (extend_bounded_lie_filtration L c s) (extend_bounded_lie_filtration L c s') :=
  (orthogonal_sum_compatibility (compatible_pair_smul_1 (compatible_pair_of_ne hM h) c) ((compatible_pair_map_iff_1 _ _).2 o) (weighted_operator_cone_bound hM h c _) (weighted_operator_cone_bound hM h c _)).1

theorem operator_preserves_comparison (h : s ≠ s') (o : Mri_100.compatible_ring_filtrations (L s) (L s')) {y : BoundedLieFiltration M} (k : Mri_100.weighted_witt_matrix_condition (L s) (L s') y) :
    Mri_100.weighted_witt_matrix_condition (extend_bounded_lie_filtration L c s) (extend_bounded_lie_filtration L c s') (map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace y) :=
  ((compatible_filtration_pair hM h o).filtration_split_iff _).2 <|
    (orthogonal_sum_compatibility (compatible_pair_smul_1 (compatible_pair_of_ne hM h) c) ((compatible_pair_map_iff_1 _ _).2 o) (weighted_operator_cone_bound hM h c _) (weighted_operator_cone_bound hM h c _)).2 _
      (weighted_operator_cone_bound hM h c y) ((((compatible_pair_map_iff_1 _ _).2 o).filtration_split_iff _).1 (map_weighted_matrix_condition _ _ o k))

theorem deformed_measure_eq_convolution (hc : c ≠ 0) (s : OnePoint K) : (extend_bounded_lie_filtration L c s).exists_computable_theta_level = (L s).exists_computable_theta_level ∗ mem_of_recursive_expansion (c * (1 / 2)) := by
  have prod := Mri_100.product_measure_identity (x := map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace (L s)) (y := c • exists_monic_annihilator_of_commute M s) fun a b =>
    independent_subspace_product (filtration_steps_generated hM) ⟨_, rfl⟩ ⟨s, _, Mri_100.smul_step_bounds hc _ b⟩
  rw [extend_bounded_lie_filtration, Mri_100.theta_level_add_eq_map, prod, map_mem_cone_of_maps_generators, Mri_100.filtration_map_level,
    scaled_measure_parameter (x := exists_monic_annihilator_of_commute M s) (step_sub_half_eq_of_integral (L := PeriodPairCorrespondence (energy_gap_le_perturbed_norm_sq M)) (energy_gap_preserves_normalization hM) (fiber_measure_eq_half hM s)) hc]
  rfl

theorem deformation_distance_eq_half_scale (s : OnePoint K) : dist (map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace (L s)) (extend_bounded_lie_filtration L c s) = c * (1 / 2) := by
  rw [extend_bounded_lie_filtration, dist_add_right_1, gauss_valuation_smul, exists_monic_annihilator_of_commute, matrix_estimate_radius_eq_half (L := PeriodPairCorrespondence (energy_gap_le_perturbed_norm_sq M)) (energy_gap_preserves_normalization hM) (fiber_measure_eq_half hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem frame_interpolation_constraints {L : OnePoint K → BoundedLieFiltration M} {y : BoundedLieFiltration M} : filtration_family_condition L y ↔
    Mri_100.weighted_witt_matrix_condition (L (exists_intermediate_field_with_indep_generators p (0 : ZMod p))) (L (exists_intermediate_field_with_indep_generators p (1 : ZMod p))) y ∧
      Mri_100.weighted_witt_matrix_condition (L (exists_intermediate_field_with_indep_generators p (0 : ZMod p))) (L (exists_intermediate_field_with_indep_generators p .infty)) y ∧
        Mri_100.weighted_witt_matrix_condition (L (exists_intermediate_field_with_indep_generators p (1 : ZMod p))) (L (exists_intermediate_field_with_indep_generators p .infty)) y := by
  rw [one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty, filtration_family_condition]

omit [CharP K p] [IsAlgClosed K] in
theorem weighted_matrix_condition_transfer {M' : Fin_101.{0} K} {L : OnePoint K → BoundedLieFiltration M} {L' : OnePoint K → BoundedLieFiltration M'} {y : BoundedLieFiltration M} {y' : BoundedLieFiltration M'}
    (h : ∀ s s', s ≠ s' → Mri_100.weighted_witt_matrix_condition (L (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s')) y → Mri_100.weighted_witt_matrix_condition (L' (exists_intermediate_field_with_indep_generators p s)) (L' (exists_intermediate_field_with_indep_generators p s')) y')
    (k : filtration_family_condition L y) : filtration_family_condition L' y' :=
  (frame_interpolation_constraints p).2 (((frame_interpolation_constraints p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem prime_power_deformed_filtrations (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (i : ℕ) :
    CompatibleProjectiveFiltrations p (extend_bounded_lie_filtration L ((p : ℝ≥0) ^ i)⁻¹) where
  adj_100 s s' h := compatible_filtration_pair hM ((exists_intermediate_field_with_indep_generators p).injective.ne h) (hL.adj_100 s s' h)
  place_outside s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (finite_sum_add_of_compatible p (filtration_data_of_injective_cast K) (fun v => map_mem_cone_of_maps_generators (weighted_linear_operator M) eventually_bounded_ratio_subspace (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • exists_monic_annihilator_of_commute M v)
      (exists_intermediate_field_with_indep_generators p s) (filtration_steps_generated hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, Mri_100.smul_step_bounds ne _ a⟩).trans ?_
    rw [measure_hom_of_singleton_bounds, hL.place_outside s, (rescaled_lattice_map p (annihilator_submodule_map p hM) i).place_outside s, extend_bounded_lie_filtration]

omit [IsAlgClosed K] in
theorem rank_preserving_hom_comp {N P : Fin_101.{0} K} {φ : M.toint_102.Hom N.toint_102} (hφ : ∀ A, eta_100 (M := N) (φ.app Unit A) = eta_100 A)
    {ψ : N.toint_102.Hom P.toint_102} (hψ : ∀ A, eta_100 (M := P) (ψ.app Unit A) = eta_100 A) (A : M.Sub Unit) :
    eta_100 (M := P) ((ψ.comp φ).app Unit A) = eta_100 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem cone_map_comp_apply {N P : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) (hφ) (ψ : N.toint_102.Hom P.toint_102) (hψ) (x : BoundedLieFiltration M) :
    map_mem_cone_of_maps_generators (ψ.comp φ) (rank_preserving_hom_comp hφ hψ) x = map_mem_cone_of_maps_generators ψ hψ (map_mem_cone_of_maps_generators φ hφ x) := Mri_100.ext rfl

structure ScaleStepHypotheses (L : OnePoint K → BoundedLieFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : Fin_101.{0} K
  mass : N.paired_integrals_eq_diagonal = 1
  φ : M.toint_102.Hom N.toint_102
  preserves_multiplier : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A
  T : OnePoint K → BoundedLieFiltration N
  measure_structure_of_indicator : CompatibleProjectiveFiltrations p T
  the_104 : ∀ s s' y, s ≠ s' → Mri_100.weighted_witt_matrix_condition (L (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s')) y →
    Mri_100.weighted_witt_matrix_condition (T (exists_intermediate_field_with_indep_generators p s)) (T (exists_intermediate_field_with_indep_generators p s')) (map_mem_cone_of_maps_generators φ preserves_multiplier y)
  dist_le : ∀ s, dist (T s) (map_mem_cone_of_maps_generators φ preserves_multiplier (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, Mri_100.BoundedFiltration y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).prime_weight_bound_of_uniform_estimate A)
  law : ∀ s, (T s).exists_computable_theta_level = (L s).exists_computable_theta_level ∗ ν

variable {p} {L : OnePoint K → BoundedLieFiltration M} {r r' : ℝ} {ν : Measure ℝ}

def ScaleStepHypotheses.exists_bounded_local_ideal_expansion (hM : M.paired_integrals_eq_diagonal = 1) (hL : CompatibleProjectiveFiltrations p L) : ScaleStepHypotheses p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.analytic_at_matrix_of _
  preserves_multiplier _ := rfl
  T := L
  measure_structure_of_indicator := hL
  the_104 _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ Mri_100.bounded_filtration_truncate (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def ScaleStepHypotheses.resolution_step_of_smooth [SFinite ν] (S : ScaleStepHypotheses p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    ScaleStepHypotheses p L r' (ν ∗ mem_of_recursive_expansion ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := energy_gap_le_perturbed_norm_sq S.N
  mass := energy_gap_preserves_normalization S.mass
  φ := (weighted_linear_operator S.N).comp S.φ
  preserves_multiplier := rank_preserving_hom_comp S.preserves_multiplier eventually_bounded_ratio_subspace
  T := extend_bounded_lie_filtration S.T ((p : ℝ≥0) ^ i)⁻¹
  measure_structure_of_indicator := prime_power_deformed_filtrations p S.mass S.measure_structure_of_indicator i
  the_104 s s' y ne k := by
    rw [cone_map_comp_apply S.φ S.preserves_multiplier _ eventually_bounded_ratio_subspace]
    exact operator_preserves_comparison S.mass ((exists_intermediate_field_with_indep_generators p).injective.ne ne) (S.measure_structure_of_indicator.adj_100 s s' ne) (S.the_104 s s' y ne k)
  dist_le s := by
    rw [cone_map_comp_apply S.φ S.preserves_multiplier _ eventually_bounded_ratio_subspace]
    refine (dist_triangle_left _ _ (map_mem_cone_of_maps_generators (weighted_linear_operator S.N) eventually_bounded_ratio_subspace (S.T s))).trans ?_
    have := (isometry_cone_map (weighted_linear_operator S.N) eventually_bounded_ratio_subspace).dist_eq (S.T s) (map_mem_cone_of_maps_generators S.φ S.preserves_multiplier (L s))
    exact (add_le_add (deformation_distance_eq_half_scale S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, mab_100⟩ := S.tail s A
    refine ⟨map_mem_cone_of_maps_generators (weighted_linear_operator S.N) eventually_bounded_ratio_subspace y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • exists_monic_annihilator_of_commute S.N s,
      (BoundedFiltration.box (BoundedFiltration.ultraproduct_order_hom_transfer _ _ _ hy) ((absolute_value_filtration_bounded _).smul _)).mono (by linarith), (dist_translate_scaled_sum ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometry_cone_map _ _).dist_eq]
  law s := by
    rw [deformed_measure_eq_convolution S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def differential_bound_of_chart_power (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem chart_power_bound_pos (i₀ n : ℕ) : 0 < differential_bound_of_chart_power p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold differential_bound_of_chart_power
  positivity

theorem chart_power_bound_succ_le (i₀ n : ℕ) : 2 * differential_bound_of_chart_power p i₀ (n + 1) ≤ differential_bound_of_chart_power p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : differential_bound_of_chart_power p i₀ n = p * differential_bound_of_chart_power p i₀ (n + 1) := by
    simp only [differential_bound_of_chart_power, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (chart_power_bound_pos _ _).le

theorem chart_power_measure_bound (hM : M.paired_integrals_eq_diagonal = 1) (hL : CompatibleProjectiveFiltrations p L) (i₀ n : ℕ) :
    Nonempty (ScaleStepHypotheses p L (differential_bound_of_chart_power p i₀ 0 - differential_bound_of_chart_power p i₀ n) (iterated_convolution (differential_bound_of_chart_power p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨ScaleStepHypotheses.exists_bounded_local_ideal_expansion hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.resolution_step_of_smooth (i₀ + n) ?_⟩
    change _ + differential_bound_of_chart_power p i₀ n * _ ≤ _
    linarith [chart_power_bound_succ_le (p := p) i₀ n]
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
