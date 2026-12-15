module

public import P.FieldRangeLeOfRatiosGenerate_M08430
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.KerMaximalAndLiesOver_M07723
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RationalShadowApproximation

variable {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} (s : RationalShadowApproximation h p)

def eval_sum_elim_eq_algebra_map_mul : PrimeIdealModel L (𝓞 L) h.W.M p.1.P p.1.pol_102 :=
  ((h.eval_sum_elim_eq_algebra_map_mul p).prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2).comp (exists_computable_bound (extension_finite_condition h.toExt))
    (computable_bound_measure_preserving (extension_finite_condition h.toExt))

def arithmeticAction_1 : s.eval_sum_elim_eq_algebra_map_mul.T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) := change_point_action s.combined_coordinates_mem_range.2 (h.exists_universal_polynomial_system p) exists_map_of_aeval_eq_zero_iff s.exists_base_coordinates_of_galois_stable_line

theorem average_equivariant (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.arithmeticAction_1.app g (s.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds S) = s.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds ((h.W.act.hom g).app κ S) := by
  have hΛ := s.combined_coordinates_mem_range.2
  have hcp : (exists_computable_bound (extension_finite_condition h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (exists_map_of_aeval_eq_zero_iff g)).app κ ((exists_computable_bound (extension_finite_condition h.toExt)).app κ S) :=
    (exists_residue_permutation_hom h.W (extension_finite_condition h.toExt)).choose_spec.2.2 g S
  show (h.exists_universal_polynomial_system p).app (exists_map_of_aeval_eq_zero_iff g) (reduce_submodule hΛ ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((exists_computable_bound (extension_finite_condition h.toExt)).app κ S))) =
    reduce_submodule hΛ ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((exists_computable_bound (extension_finite_condition h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.average_equivariant p (exists_map_of_aeval_eq_zero_iff g)]
  have hX : (h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((exists_computable_bound (extension_finite_condition h.toExt)).app κ S) ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.C κ :=
    ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 _).1.1
  unfold reduce_submodule
  rw [(h.exists_universal_polynomial_system p).log_quadratic_bound (exists_map_of_aeval_eq_zero_iff g) ((h.eval_sum_elim_eq_algebra_map_mul p).T.matrix_card_le κ (pow_mem_of_trivial_reduction hΛ κ)) ((h.eval_sum_elim_eq_algebra_map_mul p).T.iterate_mem_ratio_closure _ _ hX),
    (h.exists_universal_polynomial_system p).exists_uniform_valuation_bound_of_is_algebraic (exists_map_of_aeval_eq_zero_iff g) _ _ hX, stabilizer_preserves_power hΛ (h.exists_universal_polynomial_system p) (s.exists_base_coordinates_of_galois_stable_line g) κ]

theorem admissible_action_comparison (g : configuration_permutation_subgroup prime_measure_index) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.eval_sum_elim_eq_algebra_map_mul.T.C κ, s.arithmeticAction_1.app g (s.eval_sum_elim_eq_algebra_map_mul.frobenius_descent_of_stable t S) = s.eval_sum_elim_eq_algebra_map_mul.frobenius_descent_of_stable t (s.arithmeticAction_1.app g S) := by
  intro S hS
  exact h.admissible_action_comparison p (exists_map_of_aeval_eq_zero_iff g) t S hS

theorem exists_subquotient_order_hom : ∃ (R : Fin_101.{0} (prime_field_alg_closure p.1.P)) (Z : GradedCoefficientSystem s.eval_sum_elim_eq_algebra_map_mul p.1.ι R) (degree_factor : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) R),
    ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (degree_factor.hom g).app κ (Z.red S) := by
  haveI : p.1.pol_102.IsMaximal := (ker_maximal_and_lies_over (p.1.P : ℕ) p.1.ι).1
  exact valuation_specialization_of_injective s.eval_sum_elim_eq_algebra_map_mul p.1.ι rfl s.arithmeticAction_1 (⟨h.W.act, h.W.ratio_multiplier_eq⟩ : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) h.W.M)
    s.average_equivariant s.admissible_action_comparison

def exists_common_exceptional_integer (y : h.W.M.F) : ℝ := (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y.exists_maximal_ideal_of_valuation) s.field_range_le_of_ratios_generate

namespace GaloisExtension_2

theorem valuation_point_retraction {y : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y.exists_maximal_ideal_of_valuation = y := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [hy, neg_zero, Mri_100.scalar_action_zero]

theorem sum_index_scalar_action (y : h.W.M.F) (c : ℝ) :
    (sum_index_at h.toExt).φ (y.represents_ultralimit_scalar_action c) = ((sum_index_at h.toExt).φ y).represents_ultralimit_scalar_action c :=
  Mri_100.filtration_ext_of_dense dense_univ fun a _ => by
    simp only [sum_index_at, field_transform_1, Fin_101.map_filtration_step_2, Mri_100.shift_step]

theorem extension_coordinate_eq (y : h.W.M.F) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) :
    (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y.exists_maximal_ideal_of_valuation) n = (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) n := by
  have e : y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) := rfl
  rw [e, sum_index_scalar_action]
  have := (h.exists_alg_closed_valuation_extension p).bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) ((sum_index_at h.toExt).φ y) n
  simpa using this

theorem gluing_valuation_eq_zero {n : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X} (hn : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0) :
    (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n) = 0 := by
  have hΛ : (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing s.field_range_le_of_ratios_generate.pt.1 = 0 := s.combined_coordinates_mem_range.1
  have e : ((h.eval_sum_elim_eq_algebra_map_mul p).T.prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2).toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 := hn
  rw [chart_density_difference s.combined_coordinates_mem_range.2 n.pt.2, hΛ] at e
  have ht : (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n).pt.1 = n.pt.1 := change_point_fst s.combined_coordinates_mem_range.2 n
  show (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n).pt.1 = 0
  calc (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n).pt.1 = (h.eval_sum_elim_eq_algebra_map_mul p).T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem valuation_pairing_difference (y : h.W.M.F) {n : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X} (hn : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0) :
    s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b y n = (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n) -
      (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) s.field_range_le_of_ratios_generate := by
  have e1 := map_cone_generators_apply ((h.eval_sum_elim_eq_algebra_map_mul p).prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2) (exists_computable_bound (extension_finite_condition h.toExt))
    (computable_bound_measure_preserving (extension_finite_condition h.toExt)) y n
  have e2 := change_point_value s.combined_coordinates_mem_range.2 s.combined_coordinates_mem_range.1 ((sum_index_at h.toExt).φ y) (gluing_valuation_eq_zero s hn)
  have spe_100 : (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2).symm (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n) = n := (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.eval_sum_elim_eq_algebra_map_mul p).prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2).exists_alg_closed_valuation_extension.b ((sum_index_at h.toExt).φ y)) spe_100.symm

end GaloisExtension_2

theorem exists_branched_fibers_and_pullback : ∀ x x' : configuration_space prime_measure_index, x.EventualResidueModel → x'.EventualResidueModel → Mri_100.compatible_ring_filtrations (h.W.F x) (h.W.F x') →
    ∀ n : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X, s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0 →
      s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b (h.W.F x) n + s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' h_loc_8599 n hn
  rw [GaloisExtension_2.valuation_pairing_difference s _ hn, GaloisExtension_2.valuation_pairing_difference s _ hn]
  have h1 := compatible_residue_pairing (h := h) (p := p) hx hx' h_loc_8599 _ (GaloisExtension_2.gluing_valuation_eq_zero s hn)
  have h2 := s.compatible_pairing_sum_nonneg hx hx' h_loc_8599
  linarith

theorem exceptional_integer_smul (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : s.exists_common_exceptional_integer (g • y) = s.exists_common_exceptional_integer y := by
  have e1 : (g • y).exists_maximal_ideal_of_valuation = g • y.exists_maximal_ideal_of_valuation := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix]
    unfold Mri_100.exists_maximal_ideal_of_valuation
    rw [h.W.permutation_scalar_action, h.W.projection_coloring_invariant]
  have e2 : (sum_index_at h.toExt).φ (g • y.exists_maximal_ideal_of_valuation) = exists_map_of_aeval_eq_zero_iff g • (sum_index_at h.toExt).φ y.exists_maximal_ideal_of_valuation :=
    matrix_projection_smul _ g y.exists_maximal_ideal_of_valuation
  have hfix : (h.exists_universal_polynomial_system p).ordered_iso_apply_mem (exists_map_of_aeval_eq_zero_iff g) s.field_range_le_of_ratios_generate = s.field_range_le_of_ratios_generate := ProjectiveKobayashiChain.ext (Subtype.ext (s.exists_base_coordinates_of_galois_stable_line g))
  have := MaskedCoefficientBounds.pairing_action_invariant h p (exists_map_of_aeval_eq_zero_iff g) ((sum_index_at h.toExt).φ y.exists_maximal_ideal_of_valuation) s.field_range_le_of_ratios_generate
  rw [hfix] at this
  unfold exists_common_exceptional_integer
  rw [e1, e2, NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact this

theorem abs_sub_le_dist_mul (y y' : h.W.M.F) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy' : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    |s.exists_common_exceptional_integer y - s.exists_common_exceptional_integer y'| ≤ dist y y' * s.sum_nat_abs_coeff_le := by
  unfold exists_common_exceptional_integer
  rw [GaloisExtension_2.valuation_point_retraction hy, GaloisExtension_2.valuation_point_retraction hy']
  set a := (sum_index_at h.toExt).φ y
  set a' := (sum_index_at h.toExt).φ y'
  have hl := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties a a').2.2.2.2 s.field_range_le_of_ratios_generate ProjectiveKobayashiChain.o s.combined_coordinates_mem_range.1 (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero
  simp only [Place_1.base_value_eq_zero, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (field_transform_1 _ y) (field_transform_1 _ y') = dist y y'
    exact (Fin_101.isometry_cone_map _ (fun A => computable_bound_measure_preserving (extension_finite_condition h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.exists_maximal_ideal_of_valuation a'.exists_maximal_ideal_of_valuation ≤ dist y y' := by
    have e := Mri_100.dist_sq_eq_base_add_coord_sq (h.exists_alg_closed_valuation_extension p).pairing_singleton_eq_integral a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.exists_maximal_ideal_of_valuation) (y := a'.exists_maximal_ideal_of_valuation), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.mul_volume_ball_le_lintegral_of_circle_average - a'.mul_volume_ball_le_lintegral_of_circle_average)]
  have hd : dist s.field_range_le_of_ratios_generate ProjectiveKobayashiChain.o ≤ s.sum_nat_abs_coeff_le := s.dist_le_sum_abs_sub
  calc _ ≤ dist a.exists_maximal_ideal_of_valuation a'.exists_maximal_ideal_of_valuation * dist s.field_range_le_of_ratios_generate ProjectiveKobayashiChain.o := hl
    _ ≤ dist y y' * s.sum_nat_abs_coeff_le :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem uniform_polynomial_criterion_zero : s.exists_common_exceptional_integer 0 = 0 := by
  have e : (sum_index_at h.toExt).φ (0 : h.W.M.F) = 0 :=
    Fin_101.cone_map_zero _ (fun A => computable_bound_measure_preserving (extension_finite_condition h.toExt) Unit A)
  have h0 : (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ 0) s.field_range_le_of_ratios_generate = 0 := by
    rw [e]
    exact base_coefficient_zero s.combined_coordinates_mem_range.1
  exact (GaloisExtension_2.extension_coordinate_eq (p := p) 0 s.field_range_le_of_ratios_generate).trans h0

theorem regular_of_not_mem_branch_range (y : h.W.M.F) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : -(isi_100 (exi_148 y) * s.sum_nat_abs_coeff_le) ≤ s.exists_common_exceptional_integer y := by
  unfold exists_common_exceptional_integer
  rw [GaloisExtension_2.valuation_point_retraction hy]
  exact s.valuation_pairing_comparison hy

theorem exceptional_integer_eq_at_maximal_ideal (y : h.W.M.F) : s.exists_common_exceptional_integer y = s.exists_common_exceptional_integer y.exists_maximal_ideal_of_valuation := by
  unfold exists_common_exceptional_integer
  rw [Mri_100.valuation_projection_idem (h.exists_alg_closed_valuation_extension p).pairing_singleton_eq_integral]

theorem matrix_relation_of_modular_compatibility : ∀ n' : s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X, s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.compact_chart_density_gluing n' = 0 →
    ∃ n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X, (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0 ∧
      ∀ y : h.W.M.F, (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) n = s.exists_common_exceptional_integer y + s.eval_sum_elim_eq_algebra_map_mul.exists_alg_closed_valuation_extension.b y n' := by
  intro n' hn'
  refine ⟨trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 n', GaloisExtension_2.gluing_valuation_eq_zero s hn', fun y => ?_⟩
  have ho : s.exists_common_exceptional_integer y = (h.exists_alg_closed_valuation_extension p).b ((sum_index_at h.toExt).φ y) s.field_range_le_of_ratios_generate := GaloisExtension_2.extension_coordinate_eq (p := p) y s.field_range_le_of_ratios_generate
  rw [GaloisExtension_2.valuation_pairing_difference s y hn', ho]
  ring

def differential_height_of_lattice_pairs : EquivariantResidueModel h (sum_index_at h.toExt) p where
  eval_sum_elim_eq_algebra_map_mul := s.eval_sum_elim_eq_algebra_map_mul
  R := s.exists_subquotient_order_hom.choose
  res := s.exists_subquotient_order_hom.choose_spec.choose
  exists_universal_polynomial_system := s.arithmeticAction_1
  average_equivariant := s.average_equivariant
  admissible_action_comparison := s.admissible_action_comparison
  siegel_transform_1 := s.exists_subquotient_order_hom.choose_spec.choose_spec.choose
  specialize_action := s.exists_subquotient_order_hom.choose_spec.choose_spec.choose_spec
  line := s.exists_branched_fibers_and_pullback
  len := s.sum_nat_abs_coeff_le
  exp_succ_sub_exp_nonneg := s.exp_succ_sub_exp_nonneg
  off := s.exists_common_exceptional_integer
  exceptional_integer_smul := s.exceptional_integer_smul
  abs_sub_le_dist_mul := s.abs_sub_le_dist_mul
  uniform_polynomial_criterion_zero := s.uniform_polynomial_criterion_zero
  regular_of_not_mem_branch_range := s.regular_of_not_mem_branch_range
  exceptional_integer_eq_at_maximal_ideal := s.exceptional_integer_eq_at_maximal_ideal
  link := s.matrix_relation_of_modular_compatibility

theorem lattice_pair_length_eq_coeff_sum : s.differential_height_of_lattice_pairs.len = s.sum_nat_abs_coeff_le := rfl

theorem differential_height_preserves_minor : s.differential_height_of_lattice_pairs.eval_sum_elim_eq_algebra_map_mul = s.eval_sum_elim_eq_algebra_map_mul := rfl

theorem extension_point_image (z : h.W.M.F) :
    trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 (s.differential_height_of_lattice_pairs.exists_fixed_tripotent_of_idempotent z) = difference_eq_sum_self_pairings (h.eval_sum_elim_eq_algebra_map_mul p) s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ z) := by
  rw [valuation_image_identity s.combined_coordinates_mem_range.2]
  exact congrArg (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2) (cone_map_preserves_fixed_point ((h.eval_sum_elim_eq_algebra_map_mul p).prime_condition_change_point s.field_range_le_of_ratios_generate.pt.1 s.combined_coordinates_mem_range.2)
    (exists_computable_bound (extension_finite_condition h.toExt)) (computable_bound_measure_preserving (extension_finite_condition h.toExt)) z)

theorem comap_height_valuation_bound_1 (y : h.W.M.F) {m : s.differential_height_of_lattice_pairs.X} (hm : s.differential_height_of_lattice_pairs.compact_chart_density_gluing m = 0) :
    s.differential_height_of_lattice_pairs.b y m = (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).local_exponent_sum_sub_correction s.field_range_le_of_ratios_generate ((sum_index_at h.toExt).φ y) (trdeg_of_independent_coordinate_polynomials s.combined_coordinates_mem_range.2 m) := by
  exact GaloisExtension_2.valuation_pairing_difference s y hm

end RationalShadowApproximation

end ExtendedRiemannHypothesis_1.Sub_100
