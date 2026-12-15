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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (X : EquivariantVectorCovectorFamily a)
include hM
theorem exists_uniform_test_data {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_loc_3802, ∀ j ≥ j₀, ∀ ϱ ≥ h_loc_3802, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : EquivariantFiltrationFamily X ε, Φ.H = X.weighted_equivariant_vector j θ ϱ ∧ (∀ Z, Φ.AlgebraicCoordinateData 0 Z) ∧ (∀ Y, Φ.RelationTerm ε Y) ∧ Φ.UniformTestBounds 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := algebraic_function_field_comparison (E := fun η => 2 * η * isi_100 X.equivariant_pairing_2) (by fun_prop) (by simp) hε
  have e₂ := algebraic_function_field_comparison (E := fun η => 4 * (p + 1) * η * isi_100 X.equivariant_pairing_2) (by fun_prop)
    (by simp) hε
  have e₃ := algebraic_function_field_comparison (E := fun η => (p + 1) * (2 * η * isi_100 X.equivariant_pairing_2) +
    p * (2 * η * isi_100 (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * isi_100 X.equivariant_pairing_2 +
      p * isi_100 (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, degree_budget⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨h_loc_3802, h_arg_14460⟩ := eventually_atTop.1
    ((tendsto_order.1 (Mri_100.tendsto_dist_approx_zero (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, h_loc_3802, fun j hj ϱ h_loc_1054 θ hθ => ?_⟩
  have hF := trace_approximation_distance_bound hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [degree_budget j hj, h_arg_14460 ϱ h_loc_1054]⟩
  refine ⟨{
    H := projective_interpolant X j (core_of_compatible_pair p X.adj_100 j θ ϱ)
    dual_equivariant g v wed_100 := hF.interpolant_equivariant g wed_100
    h_smul r v hr := projective_smul_eq X j _ hr v
    tail A := (projective_basis_dist_eq X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [interpolant_pairing_identity, hε.le]
    mean := by simp [projective_basis_action_zero, hε.le]
    local_derivation_defect_le i hi := (hF.local_derivation_defect_le i hi).trans b₁
    pairing_sum_error := hF.abs_projective_pairing_sq_le.trans b₁
    energy_gap_le_perturbed_norm_sq := hF.energy_gap_le_perturbed_norm_sq.trans (by linarith) }, rfl, fun Z int_109 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.localized_indicator_weight_sub_eq int_109
  · linarith [hF.exists_complex_lattice_realization hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (matrix_norm_nonneg _)) : 1 ≤ (1 + isi_100 (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using bounded_ratio_of_subobject_bound X j θ ϱ φ (hφ Unit) hn hk

theorem matrix_action_zero_1 (j θ ϱ) : X.weighted_equivariant_vector j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (scalar_extension_of_values X.change_box_modulus).matrix_action_value j (0 : K) (core_of_compatible_pair p X.adj_100 j θ ϱ) := by
  have key := matrix_action_translate (c := core_of_compatible_pair p X.adj_100 j θ ϱ) j (0 : K) X.compatible_vector_covector_pair
    (fun s => (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1) (compatible_core_weighted_matrix_1 X.adj_100 j θ ϱ (local_height_left X))
    (compatible_core_weighted_matrix_1 X.adj_100 j θ ϱ (local_height_right X)) (1 / 2 : ℝ≥0)
  have transformed_pair_mem : (fun s => X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (projective_line_incidence (e p 0) s) := by
    funext s; rw [incidence_zero_eq_line_vector]; exact (X.change_box_add_half s).1
  rwa [transformed_pair_mem, mul_one_div] at key

theorem matrix_action_value_zero (h : Mri_100.compatible_ring_filtrations (X.h 1) (X.f 1)) (j θ ϱ) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.weighted_equivariant_vector j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.exists_dual_coordinate_expansion.V') =
      (scalar_extension_of_values X.change_box_modulus).matrix_action_value j (0 : K) (core_of_compatible_pair p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := exists_projective_dilation (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.f 0) = X.h 1 := by rw [derivation_lift_fst, elementary_transform_swap_1]; rfl
  have hz' : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.h 0) = X.f 1 := by rw [associated_family_apply, elementary_transform_swap]; rfl
  have h' : Mri_100.compatible_ring_filtrations (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.f 0))
      (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.h 0)) := hz ▸ hz' ▸ h
  have hc := measure_hom_comparison (p := p) X.exists_dual_coordinate_expansion.adj_100 j θ ϱ (a.hom (residue_elementary_transform p 0 1)) (a.eta_100 (residue_elementary_transform p 0 1) Unit) h'
  rw [core_congr h h' hz.symm hz'.symm, matrix_action_zero_1 hM X.exists_dual_coordinate_expansion, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit,
    rank_measure_comparison (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have transformed_pair_mem : (fun s => Fin_101.map_mem_cone_of_maps_generators _ _ (X.exists_dual_coordinate_expansion.change_box_modulus s)) = fun s => X.change_box_modulus (γ • s) :=
    funext (elementary_transform_dual_coordinate X hinf hγ)
  rw [transformed_pair_mem, ← one_point_map_zero (K := K) (p := p), matrix_action_representative, hγ, mul_zero]
  rfl

theorem EquivariantFiltrationFamily.exists_derivative_of_vanishing {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : EquivariantFiltrationFamily X η) (c : weighted_atlas_transform.CoreHypotheses M),
    (∀ g, a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z = c.z ∧ a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) c.z' = c.z') →
    (∀ i ≤ 1, Mri_100.weighted_witt_matrix_condition c.z c.z' (X.f i) ∧ Mri_100.weighted_witt_matrix_condition c.z c.z' (X.h i)) →
    ∃ Φ' : EquivariantFiltrationFamily X ε, (∀ v, Φ'.H v = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)) ∧ ∀ δ, Φ.UniformTestBounds δ → Φ'.UniformTestBounds δ := by
  have e₁ := algebraic_function_field_comparison (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := algebraic_function_field_comparison (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (isi_100 X.equivariant_pairing_2 + η + isi_100 (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv the_104 => ?_⟩
  have hc : InvariantPairHypotheses X c := ⟨inv, the_104⟩
  refine ⟨{
    H := fun v => c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (Φ.H v)
    dual_equivariant g v wed_100 := by rw [hc.action_commutes_with_core, Φ.dual_equivariant g v wed_100]
    h_smul r v hr := by rw [Φ.h_smul r v hr]
    tail A := by
      have e := Mri_100.dist_truncate_sq A (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit Φ.H₀)
      rw [theta_level_mul_imaginary_unit, ← Mri_100.dist_truncate_sq, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [norm_map_1]; linarith [Φ.norm]
    mean := by rw [unit_preserves_projection_action]; linarith [Φ.mean]
    local_derivation_defect_le i hi := (hc.local_derivation_defect_le Φ i hi).trans (by linarith)
    pairing_sum_error := (hc.abs_projective_pairing_sq_le Φ).trans (by linarith)
    energy_gap_le_perturbed_norm_sq := (hc.energy_gap_le_perturbed_norm_sq Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (core_transport_of_hom c φ (hφ Unit) hn hk _)⟩

end Ari_102.PrimeLocalAnalysis
