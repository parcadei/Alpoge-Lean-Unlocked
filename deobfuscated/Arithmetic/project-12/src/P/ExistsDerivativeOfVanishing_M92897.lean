module

public import P.ScalarExtensionOfValues_M60385
import P.EnergyGapLePerturbedNormSq_M54415
import P.EnergyGapLePerturbedNormSq_M05311
import P.BoundedFiltration_M26432

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (X : EquivariantVectorCovectorFamily a)
include hM
theorem exists_uniform_test_data {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_loc_3802, ∀ j ≥ j₀, ∀ ϱ ≥ h_loc_3802, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : EquivariantFiltrationFamily X ε, Φ.H = X.weighted_equivariant_vector j θ ϱ ∧ (∀ Z, Φ.AlgebraicCoordinateData 0 Z) ∧ (∀ Y, Φ.RelationTerm ε Y) ∧ Φ.UniformTestBounds 0 := by
  have hS := matrix_norm_nonneg X.equivariant_pairing_2
  obtain ⟨η, h_loc_23411, h_loc_2265, hη⟩ := ((algebraic_function_field_comparison (E := fun η => 4 * (p + 1) * η * isi_100 X.equivariant_pairing_2)
    (by fun_prop) (by simp) hε).and ((algebraic_function_field_comparison (E := fun η =>
      (p + 1) * (2 * η * isi_100 X.equivariant_pairing_2) + p * (2 * η * isi_100 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * isi_100 X.equivariant_pairing_2 + p * isi_100 (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have h_loc_24295 : 2 * η * isi_100 X.equivariant_pairing_2 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have relation_term_weight : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, degree_budget⟩ := eventually_atTop.1 (relation_term_weight.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨h_loc_3802, h_arg_14460⟩ :=
    eventually_atTop.1 ((Mri_100.tendsto_dist_approx_zero (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, h_loc_3802, fun j hj ϱ h_loc_1054 θ hθ => ?_⟩
  have exists_integral_tuple_of_valuation_bound := trace_approximation_distance_bound hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).prime_weight_bound_of_uniform_estimate ϱ) + 2 / p ^ j ≤ η := by linarith [degree_budget j hj, h_arg_14460 ϱ h_loc_1054]
  have h : InvariantPairApproximation X j (core_of_compatible_pair p X.adj_100 j θ ϱ) η := ⟨exists_integral_tuple_of_valuation_bound.inv, exists_integral_tuple_of_valuation_bound.the_104, exists_integral_tuple_of_valuation_bound.mab_100.trans le, exists_integral_tuple_of_valuation_bound.valuation_aeval_lt_one_iff_specialize.trans le⟩
  refine ⟨{ H := projective_interpolant X j (core_of_compatible_pair p X.adj_100 j θ ϱ)
            dual_equivariant := fun g _ => h.interpolant_equivariant g
            h_smul := fun _ v hr => projective_smul_eq X j _ hr v
            tail := fun A => by rw [projective_basis_dist_eq]; linarith
            norm := by rw [interpolant_pairing_identity, sub_self, abs_zero]; exact hε.le
            mean := by rw [projective_basis_action_zero, abs_zero]; exact hε.le
            local_derivation_defect_le := fun i hi => (h.local_derivation_defect_le i hi).trans h_loc_24295
            pairing_sum_error := h.abs_projective_pairing_sq_le.trans h_loc_24295
            energy_gap_le_perturbed_norm_sq := h.energy_gap_le_perturbed_norm_sq.trans (add_le_add le_rfl h_loc_2265) }, rfl, fun Z int_109 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.localized_indicator_weight_sub_eq int_109
  · refine (h.exists_complex_lattice_realization hY).trans (add_le_add le_rfl (h_loc_23411.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (matrix_norm_nonneg _)))
  · simpa using bounded_ratio_of_subobject_bound X j θ ϱ φ (hφ Unit) hn hk
theorem matrix_action_zero_1 (j θ ϱ) : X.weighted_equivariant_vector j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (scalar_extension_of_values X.change_box_modulus).matrix_action_value j (0 : K) (core_of_compatible_pair p X.adj_100 j θ ϱ) := by
  have keep := matrix_action_translate j (0 : K) X.compatible_vector_covector_pair (fun s => (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1)
    (compatible_core_weighted_matrix_1 (p := p) X.adj_100 j θ ϱ (local_height_left X)) (compatible_core_weighted_matrix_1 X.adj_100 j θ ϱ (local_height_right X)) (1 / 2)
  simp only [(X.change_box_add_half _).1, mul_one_div] at keep
  rw [weighted_equivariant_vector, incidence_zero_eq_line_vector, keep]
theorem matrix_action_value_zero (h : Mri_100.compatible_ring_filtrations (X.h 1) (X.f 1)) (j θ ϱ) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.weighted_equivariant_vector j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.exists_dual_coordinate_expansion.V') =
      (scalar_extension_of_values X.change_box_modulus).matrix_action_value j (0 : K) (core_of_compatible_pair p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := exists_projective_dilation (p := p) (neg_ne_zero.2 one_ne_zero)
  have adj_100 := (compatible_pair_map_iff (a.hom (residue_elementary_transform p 0 1)) (a.eta_100 _ Unit)).2 X.exists_dual_coordinate_expansion.adj_100
  have cells := measure_hom_comparison (p := p) X.exists_dual_coordinate_expansion.adj_100 j θ ϱ _ _ adj_100
  have hf : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.f 0) = X.h 1 := by rw [derivation_lift_fst, elementary_transform_swap_1, Equiv.swap_apply_left]
  have hh : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.h 0) = X.f 1 := by rw [associated_family_apply, elementary_transform_swap, Equiv.swap_apply_left]
  rw [core_congr (p := p) adj_100 h hf hh] at cells
  have transformed_pair_mem : (fun s => Fin_101.map_mem_cone_of_maps_generators (a.hom (residue_elementary_transform p 0 1)) (a.eta_100 _ Unit) (X.exists_dual_coordinate_expansion.change_box_modulus s)) = fun s => X.change_box_modulus (γ • s) :=
    funext (elementary_transform_dual_coordinate X h₁ h₂)
  rw [matrix_action_zero_1 hM, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, rank_measure_comparison _ _ _ _ _ _ _ cells.1 cells.2, transformed_pair_mem, ← one_point_map_zero (p := p), matrix_action_representative,
    h₂, mul_zero]
theorem EquivariantFiltrationFamily.exists_derivative_of_vanishing {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : EquivariantFiltrationFamily X η) (c : weighted_atlas_transform.CoreHypotheses M),
    (∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z' = c.z') →
    (∀ i ≤ 1, Mri_100.weighted_witt_matrix_condition c.z c.z' (X.f i) ∧ Mri_100.weighted_witt_matrix_condition c.z c.z' (X.h i)) →
    ∃ Φ' : EquivariantFiltrationFamily X ε, (∀ v, Φ'.H v = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)) ∧ ∀ δ, Φ.UniformTestBounds δ → Φ'.UniformTestBounds δ := by
  obtain ⟨η, h_loc_23411, h_loc_2265, hη⟩ := ((algebraic_function_field_comparison (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((algebraic_function_field_comparison (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv the_104 => ?_⟩
  have h : InvariantPairHypotheses X c := ⟨inv, the_104⟩
  have tail (A : ℝ≥0) : dist (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀) ((c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀).prime_weight_bound_of_uniform_estimate A) = dist Φ.H₀ (Φ.H₀.prime_weight_bound_of_uniform_estimate A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Mri_100.dist_truncate_sq, Mri_100.dist_truncate_sq, theta_level_mul_imaginary_unit]
  refine ⟨{ H := fun v => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)
            dual_equivariant := fun g v wed_100 => by rw [h.action_commutes_with_core, Φ.dual_equivariant g v wed_100]
            h_smul := fun r v hr => by rw [Φ.h_smul r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [norm_map_1]; exact Φ.norm.trans le
            mean := by rw [unit_preserves_projection_action]; exact Φ.mean.trans le
            local_derivation_defect_le := fun i hi => (h.local_derivation_defect_le Φ i hi).trans le
            pairing_sum_error := (h.abs_projective_pairing_sq_le Φ).trans h_loc_23411
            energy_gap_le_perturbed_norm_sq := (h.energy_gap_le_perturbed_norm_sq Φ hM).trans (add_le_add le_rfl h_loc_2265) }, fun _ => rfl,
    fun δ der_100 N φ hφ n n' hn hk => ?_⟩
  exact (der_100 N φ hφ n n' hn hk).trans (core_transport_of_hom c φ (hφ Unit) hn hk _)

end Ari_102.PrimeLocalAnalysis
