module

public import P.CardOnePointTriple_M16222
public import P.HomogeneousZeroOfLinearTests_M27065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators

def projective_interpolant (X : EquivariantVectorCovectorFamily a) (j : ℕ) (c : CoreHypotheses M) (v : finite_coordinate_space p) : M.F :=
  (scalar_extension_of_values fun s => X.F (projective_line_incidence v s)).matrix_action_value j (0 : K) c
structure InvariantPairApproximation (X : EquivariantVectorCovectorFamily a) (j : ℕ) (c : CoreHypotheses M) (η : ℝ) : Prop where
  inv : ∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z' = c.z'
  the_104 : ∀ x, X.local_height_condition_on_valuation_subring 0 x → Mri_100.weighted_witt_matrix_condition c.z c.z' x
  mab_100 : dist (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  valuation_aeval_lt_one_iff_specialize : dist (((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem core_congr {n n' m m' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (h' : Mri_100.compatible_ring_filtrations m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    core_of_compatible_pair p h j θ ϱ = core_of_compatible_pair p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem trace_approximation_distance_bound (hM : M.paired_integrals_eq_diagonal = 1) (X : EquivariantVectorCovectorFamily a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    InvariantPairApproximation X j (core_of_compatible_pair p X.adj_100 j θ ϱ) (dist (X.f 0) ((X.f 0).prime_weight_bound_of_uniform_estimate ϱ) + 2 / p ^ j) := by
  have Q : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => compatible_core_weighted_matrix_1 X.adj_100 j θ ϱ, ?_, ?_⟩
  · have adj_100 := (compatible_pair_map_iff (a.hom (exists_reindex_transcendence_basis p subsequence_embedding g)) (a.eta_100 _ Unit)).2 X.adj_100
    have h := measure_hom_comparison (p := p) X.adj_100 j θ ϱ _ _ adj_100
    rw [core_congr (p := p) adj_100 X.adj_100 (action_fixes_initial_vector X g) (action_fixes_initial_covector X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (dist_prime_weight_le X.adj_100 j θ ϱ hM hθ).1
  · rw [Q]; exact (dist_prime_weight_le X.adj_100 j θ ϱ hM hθ).2

variable (X : EquivariantVectorCovectorFamily a) (j : ℕ) (c : CoreHypotheses M)
theorem projective_matrix_action_zero : projective_interpolant X j c (e p 0) = (scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)).matrix_action_value j (0 : K) c := by rw [projective_interpolant, incidence_zero_eq_line_vector]
theorem pairing_eq_projective_weight : isi_100 X.equivariant_pairing_2 = projective_family_weight_2 fun s => X.F (projective_line_vector_1 s) := rfl
theorem projective_smul_eq {r : ZMod p} (hr : r ≠ 0) (v : finite_coordinate_space p) : projective_interpolant X j c (r • v) = projective_interpolant X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_projective_dilation hr
  simp only [projective_interpolant, incidence_equivariant_scaling X hr h₁ h₂]
  rw [← one_point_map_zero (p := p), matrix_action_representative (fun s => X.F (projective_line_incidence v s)), h₂, mul_zero]
theorem interpolant_preserves_theta_level : (projective_interpolant X j c (e p 0)).exists_computable_theta_level = X.equivariant_pairing_2.exists_computable_theta_level := by rw [projective_matrix_action_zero, theta_level_eq_infty, equivariant_pairing_2]
theorem interpolant_pairing_identity : isi_100 (projective_interpolant X j c (e p 0)) = isi_100 X.equivariant_pairing_2 := by rw [projective_matrix_action_zero, matrix_action_weight_eq, pairing_eq_projective_weight]
theorem projective_basis_action_zero : (projective_interpolant X j c (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, interpolant_preserves_theta_level, ← Mri_100.mul_volume_ball_le_lintegral_of_circle_average, equivariant_pairing_2, action_value_sum]
  exact Finset.sum_eq_zero fun s _ => X.eventual_residue_invariants (basis_add_smul_ne_zero s)
theorem projective_basis_dist_eq (A : ℝ≥0) : dist (projective_interpolant X j c (e p 0)) ((projective_interpolant X j c (e p 0)).prime_weight_bound_of_uniform_estimate A) =
    dist X.equivariant_pairing_2 (X.equivariant_pairing_2.prime_weight_bound_of_uniform_estimate A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Mri_100.dist_truncate_sq, Mri_100.dist_truncate_sq, interpolant_preserves_theta_level]
theorem bounded_ratio_of_subobject_bound (θ : ℝ) (ϱ : ℕ) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) {n n' : N.F} (hn : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ x, Mri_100.weighted_witt_matrix_condition n n' (Fin_101.map_mem_cone_of_maps_generators φ hφ x)) : ∑ s, matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ (X.F (projective_line_vector_1 s))) n ≤
      matrix_family_bilinear_form (Fin_101.map_mem_cone_of_maps_generators φ hφ (projective_interpolant X j (core_of_compatible_pair p X.adj_100 j θ ϱ) (e p 0))) n := by
  have adj_100 := (compatible_pair_map_iff φ hφ).2 X.adj_100
  obtain ⟨hz, hz'⟩ := measure_hom_comparison (p := p) X.adj_100 j θ ϱ φ hφ adj_100
  rw [projective_matrix_action_zero, rank_measure_comparison _ _ _ _ φ hφ _ hz hz']
  exact matrix_action_pairing _ _ _ (compatible_core_weighted_matrix_1 adj_100 j θ ϱ (exists_common_matrix_levels adj_100 hn (hk _) (hk _)).1)

namespace InvariantPairApproximation
variable {X j c} {η : ℝ} (h : InvariantPairApproximation X j c η)
include h
theorem interpolant_equivariant (g : residue_linear_subgroup p) {v : finite_coordinate_space p} (wed_100 : v ≠ 0) :
    a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (projective_interpolant X j c v) = projective_interpolant X j c (g.1 v) := by
  rw [projective_interpolant, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, rank_measure_comparison _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, projective_interpolant]
  congr 2
  funext s
  exact (X.equivariant_on_nonzero _ _ (projective_incidence_ne_zero wed_100 s)).trans (congrArg X.F (projective_incidence_equivariant g v s))
theorem localized_indicator_weight_sub_eq {Z : M.F} (int_109 : X.local_height_condition_on_valuation_subring 0 Z) : ∑ s, matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) Z ≤ matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) Z := by
  rw [projective_matrix_action_zero]; exact matrix_action_pairing _ _ _ (h.the_104 Z int_109)
theorem shadow_frame_of_admissible_sequence : matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) X.V = (p + 1) * isi_100 (X.f 0) ^ 2 ∧ HomogeneousEliminationData X.V X.V' (projective_interpolant X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := bilinear_form_scalar_extension j (0 : K) X.compatible_vector_covector_pair (weighted_projective_vector X) (h.the_104 _ (local_height_left X))
    (h.the_104 _ (local_height_right X))
  rw [← projective_matrix_action_zero] at eq par
  simp only [projective_pairing_eq_square, sum_projective_line_const] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem scaled_pairing_sub_quad_le {y : M.F} (hy : Mri_100.weighted_witt_matrix_condition c.z c.z' y) : local_derivation_defect (X.f 0) (X.h 0) y ≤ 2 * η * isi_100 y := by
  set δ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹
  have par : HomogeneousEliminationData (δ • c.z) (δ • c.z') y := HomogeneousEliminationData.bilinear_rat_smul_left ((c.adj_100.filtration_split_iff y).1 hy) δ
  have h₁ := (pairing_sub_le_dist_mul_norm y _ _).trans (mul_le_mul_of_nonneg_left h.mab_100 (matrix_norm_nonneg y))
  have h₂ := (pairing_sub_le_dist_mul_norm y _ _).trans (mul_le_mul_of_nonneg_left h.valuation_aeval_lt_one_iff_specialize (matrix_norm_nonneg y))
  rw [HomogeneousEliminationData] at par
  rw [local_derivation_defect]; linarith
theorem interpolant_error_le : local_derivation_defect (X.f 0) (X.h 0) (projective_interpolant X j c (e p 0)) ≤ 2 * η * isi_100 X.equivariant_pairing_2 := by
  rw [← interpolant_pairing_identity X j c]; exact h.scaled_pairing_sub_quad_le (TranscendentalParameter.matrix_action_filtration_compatible _ _ _ _)
theorem pairing_projective_interpolant : matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (X.f 1) =
    matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (X.h 0) + (p + 1) * isi_100 (X.f 0) ^ 2 := by
  rw [filtration_one_eq_sum, HomogeneousEliminationData.pairing_box_add_of_opposite X.compatible_vector_covector_pair (elimination_data_initial X) h.shadow_frame_of_admissible_sequence.2, h.shadow_frame_of_admissible_sequence.1]
theorem interpolant_derivation_defect :
    local_derivation_defect (X.f 1) (X.h 1) (projective_interpolant X j c (e p 0)) = local_derivation_defect (X.f 0) (X.h 0) (projective_interpolant X j c (e p 0)) := by
  have par := h.shadow_frame_of_admissible_sequence.2
  rw [local_derivation_defect, local_derivation_defect, h.pairing_projective_interpolant, first_step_eq_sum,
    HomogeneousEliminationData.pairing_box_add_of_opposite ((binary_sum_comm _ _).trans X.compatible_vector_covector_pair) (homogeneous_elimination_data_1 X).symm par.symm, ← h.shadow_frame_of_admissible_sequence.1]
  rw [HomogeneousEliminationData] at par
  linarith
theorem derivation_defect_nonpos : local_derivation_defect (X.f 2) (X.h 2) (projective_interpolant X j c (e p 0)) ≤ 0 := by
  have h₁ := h.localized_indicator_weight_sub_eq (local_height_zero_left X 2)
  have h₂ := h.localized_indicator_weight_sub_eq (local_height_zero_right X 2)
  simp only [projective_pairing_f_zero, projective_pairing_h_zero, Finset.sum_const_zero] at h₁ h₂
  rw [local_derivation_defect]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem nonneg_of_invariant_approximation : 0 ≤ η := dist_nonneg.trans h.mab_100
theorem local_derivation_defect_le (i : ℕ) (hi : i ≤ 2) : local_derivation_defect (X.f i) (X.h i) (projective_interpolant X j c (e p 0)) ≤ 2 * η * isi_100 X.equivariant_pairing_2 := by
  have := h.nonneg_of_invariant_approximation
  have := matrix_norm_nonneg X.equivariant_pairing_2
  interval_cases i
  · exact h.interpolant_error_le
  · exact h.interpolant_derivation_defect.trans_le h.interpolant_error_le
  · exact h.derivation_defect_nonpos.trans (by positivity)
theorem abs_projective_pairing_sq_le : |matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (X.f 0) + matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (X.f 1) - (p + 1) * isi_100 (X.f 0) ^ 2| ≤
    2 * η * isi_100 X.equivariant_pairing_2 := by
  have h₁ := h.interpolant_error_le
  have h₂ := X.adj_100.bilinear_le_adjoint_transform (projective_interpolant X j c (e p 0))
  rw [local_derivation_defect] at h₁
  rw [h.pairing_projective_interpolant, abs_le]
  constructor <;> linarith
end InvariantPairApproximation

theorem projective_estimate_eq (Y : EquivariantVectorCovectorFamily a) (s : OnePoint (ZMod p)) :
    TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (Y.F (projective_line_vector_1 s)) (scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)) =
      TranscendentalParameter.estimate_of_single_depth_weight (0 : K) (Y.f 0) (scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := extend_algebraically_independent_coordinates (a := a) s
  have has_100 : (scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)).hom (a.hom g) (a.eta_100 g Unit) =
      (scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)).exists_polynomial_mobius_transform (γ.map (algebraMap (ZMod p) K)) := by
    rw [← exists_rank_measure_multiplier, ← mobius_transform_scalar_extension]
    exact congrArg scalar_extension_of_values (funext (hg X))
  have label : Fin_101.map_mem_cone_of_maps_generators (a.hom g) (a.eta_100 g Unit) (Y.f 0) = Y.F (projective_line_vector_1 s) := by
    rw [← h₀, ← hg Y, projective_line_vector_zero, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit]
  rw [← TranscendentalParameter.depth_weight_map _ (0 : K) (Y.f 0) (a.hom g) (a.eta_100 g Unit), has_100, label, (TranscendentalParameter.depth_weight_transform _ 0 _ _ _).2.2,
    ← one_point_map_zero (p := p), ← cartier_image_smul, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem projective_dist_eq {Y : EquivariantVectorCovectorFamily a} (hY : X.local_height_condition_on_valuation_subring 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (projective_line_vector_1 s)) (Y.F (projective_line_vector_1 s)) = isi_100 (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := exists_map_basis_to_projective_vector s
  have adj_100 : X.h 0 ⊞₂ X.f 0 = 0 := (binary_sum_comm _ _).trans X.adj_100
  rw [← hg, ← X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← Y.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, (induced_map_isometry _ _).dist_eq,
    ← HomogeneousEliminationData.dist_translate_scaled_sum adj_100 (homogeneous_elimination_family X 0).symm (HomogeneousEliminationData.symm ((X.adj_100.filtration_split_iff _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.adj_100, isi_100]
variable {X j c} in
theorem InvariantPairApproximation.exists_complex_lattice_realization {η : ℝ} (h : InvariantPairApproximation X j c η) {Y : EquivariantVectorCovectorFamily a} (hY : X.local_height_condition_on_valuation_subring 0 (Y.f 0)) :
    Y.exists_aeval_compatible_specialization ≤ X.exists_aeval_compatible_specialization + 2 * (p + 1) * matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * isi_100 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * isi_100 X.equivariant_pairing_2 := by
  set ξ : scalar_extension_condition_1 p M := scalar_extension_of_values fun s => X.F (projective_line_vector_1 s)
  set δ := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q j)⁻¹
  have env := ((projective_lift_compatibility fun s => X.F (projective_line_vector_1 s)).quadratic_growth_remainder_bounds (projective_lift_compatibility fun s => Y.F (projective_line_vector_1 s))).2
  simp only [scalar_extension_error_bound, sum_projective_representatives, apply_projective_representative, projective_estimate_eq, projective_dist_eq X hY, sum_projective_line_const, scalar_extension_weight_eq] at env
  have S := matrix_norm_nonneg X.equivariant_pairing_2
  have h7 := ξ.transformed_action_estimate j (0 : K) c (Y.f 0)
  rw [core_action_fixed c (h.the_104 _ hY), ← projective_matrix_action_zero, matrix_family_pairing_comm] at h7
  have exists_eval_growth_lipschitz := ξ.weight_sub_le_dist_mul_sqrt (0 : K) (δ • c.z) (X.f 0)
  rw [scalar_extension_weight_eq, ← pairing_eq_projective_weight] at exists_eval_growth_lipschitz
  have h_loc_17669 := pairing_sub_le_dist_mul_norm (projective_interpolant X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := dist_translate_scaled_sum (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [interpolant_pairing_identity] at h_loc_17669
  have con : TranscendentalParameter.estimate_of_single_depth_weight (0 : K) (Y.f 0) ξ - TranscendentalParameter.estimate_of_single_depth_weight (0 : K) (X.f 0) ξ ≤
      matrix_family_bilinear_form (projective_interpolant X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * isi_100 X.equivariant_pairing_2 := by
    nlinarith [mul_le_mul_of_nonneg_right h.mab_100 S, mul_le_mul_of_nonneg_left (box.trans h.valuation_aeval_lt_one_iff_specialize) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [exists_aeval_compatible_specialization, exists_aeval_compatible_specialization, pairing_eq_projective_weight Y, pairing_eq_projective_weight X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
