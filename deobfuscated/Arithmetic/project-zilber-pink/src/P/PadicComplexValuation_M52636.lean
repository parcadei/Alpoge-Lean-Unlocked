module

public import P.ChartHeightEq_M22167
public import P.MapSubSumZsmul_M48901
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {ε : ℝ} (Φ : EquivariantFiltrationFamily X ε)
variable {a' : AdmissibleSubobjectAction (residue_linear_subgroup p) N} (c : EquivariantSubobjectMap (a.comp (exists_reindex_transcendence_basis p subsequence_embedding)) a') (b' : N.F)

def PadicComplexValuation (v : finite_coordinate_space p) : N.F := c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) ⊞₂ b'
variable {c b'}
theorem padic_complex_valuation_action (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') (g : residue_linear_subgroup p) {v : finite_coordinate_space p} (wed_100 : v ≠ 0) :
    a'.adjoint_sub_eq_smul_imaginary_unit g (PadicComplexValuation Φ c b' v) = PadicComplexValuation Φ c b' (g.1 v) := by
  unfold PadicComplexValuation
  rw [involution_span_identity, hb', ← Φ.dual_equivariant g v wed_100]
  exact congrArg (· ⊞₂ b') (c.map_action_1 g _).symm
theorem valuation_pairing (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    matrix_family_bilinear_form (PadicComplexValuation Φ c b' (projective_line_vector_1 s)) (PadicComplexValuation Φ c b' (projective_line_vector_1 t)) =
      matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := exists_residue_pair_2 h
  rw [← h₀, ← h₁, ← padic_complex_valuation_action Φ hb' g (exponent_ne_zero_1 0), ← padic_complex_valuation_action Φ hb' g (exponent_ne_zero_1 1), bilinear_form_invariant_1]
variable (hc : Fin_101.CompatibleMeasureSubspaces c.toMeasurePreservingSubmoduleMap Φ.b b')
include hc
theorem embedding_action_apply (v : finite_coordinate_space p) : PadicComplexValuation Φ c b' v ⊞₂ c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b = c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v) :=
  hc.adj_100.symm.double_translate_eq_self (hc.the_104 _).symm
theorem padic_complex_valuation_transport (v : finite_coordinate_space p) : Mri_100.weighted_witt_matrix_condition (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b) b' (PadicComplexValuation Φ c b' v) :=
  hc.adj_100.weighted_matrix_condition_add_2 (hc.the_104 _) hc.adj_100.weighted_matrix_self
theorem pairing_adjoint_difference (z : M.F) (v : finite_coordinate_space p) :
    matrix_family_bilinear_form (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit z) (PadicComplexValuation Φ c b' v) =
      matrix_family_bilinear_form (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit z) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)) - matrix_family_bilinear_form z Φ.b := by
  rw [PadicComplexValuation, hc.adj_100.symm.pairing_box_add_of_opposite (hc.the_104 _).symm (hc.the_104 z).symm]
  linarith [(hc.adj_100.filtration_split_iff _).1 (hc.the_104 z), hc.independent_sum_matrix_estimate z]
theorem pairing_adjoint_eq_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) : matrix_family_bilinear_form (PadicComplexValuation Φ c b' v) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b) = 0 := by
  rw [matrix_family_pairing_comm, pairing_adjoint_difference Φ hc, matrix_family_pairing_comm (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b), hc.independent_sum_matrix_estimate, pairing_base_of_ne_zero Φ wed_100, pairing_self_eq_norm_sq, sub_self]
theorem valuation_norm_sq_eq_sub {v : finite_coordinate_space p} (wed_100 : v ≠ 0) :
    isi_100 (PadicComplexValuation Φ c b' v) ^ 2 = isi_100 Φ.H₀ ^ 2 - isi_100 Φ.b ^ 2 := by
  rw [PadicComplexValuation, norm_add_sq_1, norm_map_1, chart_height_eq Φ wed_100, (norm_pairing_dist_of_sum_eq_zero hc.adj_100).1, norm_map_1]
  linarith [(hc.adj_100.filtration_split_iff _).1 (hc.the_104 (Φ.H v)), hc.independent_sum_matrix_estimate (Φ.H v), pairing_base_of_ne_zero Φ wed_100]
theorem padic_projection_zero : (PadicComplexValuation Φ c b' (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [PadicComplexValuation, Mri_100.filtration_sum_projection, hc.adj_100.mul_volume_ball_le_lintegral_of_circle_average, unit_preserves_projection_action, unit_preserves_projection_action, finite_part_eq]
  exact add_neg_cancel _
theorem pairing_nonpos_of_fixed (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) ξ = ξ) : matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, denominator_mul_height_le_prod⟩ := Φ.exists_coordinate_basis_extension.invariant_under_reindexing ⟨(k + ·), add_right_injective k⟩
  refine lower_bound_nonpos (ξ := ξ) (x := fun i => PadicComplexValuation Φ c b' (e p (k + i)))
    (fun n => (hx.sum_sq_dist_le_card_mul_sq (denominator_mul_height_le_prod ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← bilinear_form_invariant_1 a' (residue_elementary_transform p 0 (k + i)), padic_complex_valuation_action Φ hb' _ (exponent_ne_zero_1 0), residue_transform_basis_swap,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem valuation_pairing_nonpos (hb' : ∀ g, a'.adjoint_sub_eq_smul_imaginary_unit g b' = b') :
    matrix_family_bilinear_form (PadicComplexValuation Φ c b' (e p 0)) (PadicComplexValuation Φ c b' (e p 1)) ≤ 0 :=
  pairing_nonpos_of_fixed Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [padic_complex_valuation_action Φ hb' _ (exponent_ne_zero_1 1), residue_transform_basis_swap, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem orthogonal_filtration_comparison {x x' : M.F} (ho : Mri_100.compatible_ring_filtrations x x') (hb : Mri_100.weighted_witt_matrix_condition x x' Φ.b) {v : finite_coordinate_space p}
    (hH : Mri_100.weighted_witt_matrix_condition x x' (Φ.H v)) : Mri_100.weighted_witt_matrix_condition (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x') (PadicComplexValuation Φ c b' v) ∧
      matrix_family_bilinear_form (PadicComplexValuation Φ c b' v) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x) = matrix_family_bilinear_form (Φ.H v) x - matrix_family_bilinear_form Φ.b x := by
  obtain ⟨o, -, kb'⟩ := weighted_matrix_of_compatible_pair hc ho hb
  obtain ⟨trace_projected_ad_mul_ad, scaled_pairing_coeff_square_bound, -⟩ := transport_weighted_condition_and_pairings _ o hH
  refine ⟨o.weighted_matrix_condition_add_2 trace_projected_ad_mul_ad kb', ?_⟩
  rw [PadicComplexValuation, matrix_family_pairing_comm, o.pairing_add_of_complementary trace_projected_ad_mul_ad kb', matrix_family_pairing_comm (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit x), scaled_pairing_coeff_square_bound, matrix_family_pairing_comm Φ.b]
  linarith [(hc.adj_100.filtration_split_iff _).1 (hc.the_104 x), hc.independent_sum_matrix_estimate x]
theorem projective_quadratic_estimate [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hl : X.local_height_condition_on_valuation_subring 0 Φ.H₀) (t : ℝ≥0) :
    projective_family_weight_2 (fun s => Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0) ^ 2 ≤ projective_family_weight_2 (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) ^ 2 +
      (p + 1) ^ 2 * (isi_100 Φ.b ^ 2 + t ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * t * matrix_family_bilinear_form Φ.b (X.f 0)) := by
  have h_loc_13500 := compatible_pair_at X 0
  have analytic_growth_bound_of_local_estimates := local_height_base Φ hl
  obtain ⟨o, h_arg_12221, kb'⟩ := weighted_matrix_of_compatible_pair hc h_loc_13500 analytic_growth_bound_of_local_estimates
  have o' := o.symm.smul t
  have par := fun {z} (k : Mri_100.weighted_witt_matrix_condition (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.f 0)) z) =>
    (o.symm.weighted_condition_iff_elimination.1 k).bilinear_rat_smul_left t
  have polynomial_degree_bound_1 := fun s => orthogonal_filtration_comparison Φ hc h_loc_13500.symm analytic_growth_bound_of_local_estimates.symm (local_height_of_nonzero_index Φ hl (basis_add_smul_ne_zero s)).symm
  obtain ⟨h_lt_639, residue_comparison_coordinate_transform⟩ := orthogonal_sum_compatibility o' hc.adj_100 (par h_arg_12221.symm) (par kb'.symm)
  have h_loc_13085 : matrix_family_bilinear_form Φ.b (X.h 0) = matrix_family_bilinear_form Φ.H₀ (X.h 0) := by
    linarith [bilinear_form_origin_eq Φ hl, (h_loc_13500.filtration_split_iff _).1 analytic_growth_bound_of_local_estimates, (h_loc_13500.filtration_split_iff _).1 hl]
  have key : ∀ s, c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (Φ.H (projective_line_vector_1 s) ⊞₂ t • X.h 0) =
      PadicComplexValuation Φ c b' (projective_line_vector_1 s) ⊞₂ (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ t • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) := fun s => by
    rw [map_sum_of_pairing_le, adjoint_map_nnreal_smul, ← embedding_action_apply Φ hc (projective_line_vector_1 s), HomogeneousEliminationData.indep_pair_reassoc o' (par (polynomial_degree_bound_1 s).1) (par h_arg_12221.symm)]
    rw [adjoint_map_nnreal_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right,
      (transport_weighted_condition_and_pairings _ o (local_height_of_nonzero_index Φ hl (basis_add_smul_ne_zero s))).2.2]
  have hn : isi_100 (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b ⊞₂ t • c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) ^ 2 =
      isi_100 Φ.b ^ 2 + t ^ 2 * isi_100 (X.f 0) ^ 2 - 2 * t * matrix_family_bilinear_form Φ.b (X.f 0) := by
    rw [norm_add_sq_1, norm_map_1, gauss_valuation_smul, norm_map_1, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (c.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit Φ.b),
      hc.independent_sum_matrix_estimate, matrix_family_pairing_comm (X.h 0), (norm_pairing_dist_of_sum_eq_zero h_loc_13500).1]
    linear_combination 2 * (t : ℝ) * (h_loc_13500.filtration_split_iff _).1 analytic_growth_bound_of_local_estimates
  have e1 := family_weight_add_sq ((total_mass_eq_of_measure_map c.toMeasurePreservingSubmoduleMap).trans hM) (fun s => PadicComplexValuation Φ c b' (projective_line_vector_1 s)) h_lt_639
    (fun s => (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h_lt_639).2 (residue_comparison_coordinate_transform _ (par (polynomial_degree_bound_1 s).1)
      (hc.adj_100.weighted_condition_iff_elimination.1 (padic_complex_valuation_transport Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [HomogeneousEliminationData.pairing_box_add_of_opposite o' (par h_arg_12221.symm) (par (polynomial_degree_bound_1 s).1), pairing_adjoint_eq_zero Φ hc (basis_add_smul_ne_zero s),
        matrix_family_bilinear_form_smul_right, (polynomial_degree_bound_1 s).2, pairing_eq_of_invariant Φ (reindex_fixes_origin_1 X) (basis_add_smul_ne_zero s), h_loc_13085]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (matrix_norm_nonneg _) (projective_weight_le_transformed hM _ _) 2
end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
