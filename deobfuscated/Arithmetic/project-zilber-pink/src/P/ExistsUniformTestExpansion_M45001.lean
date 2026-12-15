module

public import P.ExistsDerivativeOfVanishing_M92897
public import P.CompatiblePairApproximation_M66834
public import P.MeasureConditionOfPerfectResidue_M97127
import P.ExistsRootReflectionMatrix_M75547
import P.EnergyGapLePerturbedNormSq_M05311
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators PrimeMeasureBounds_5 HadamardConeMeasures
variable [IsAlgClosed K]
theorem exists_uniform_test_expansion (hM : M.paired_integrals_eq_diagonal = 1) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantVectorCovectorFamily a)
    (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFiltrationFamily (𝒢 i₀) ε) (Ψ : EquivariantFiltrationFamily (𝒢 i₀).exists_dual_coordinate_expansion ε), Φ.UniformTestBounds ε ∧ (∀ i, Φ.equivariant_expansion_condition (𝒢 i) ε) ∧
      matrix_family_bilinear_form Ψ.sig Ψ.block_diagonal_adjoint - ε ≤ matrix_family_bilinear_form Φ.sig (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint) := by
  set X := 𝒢 i₀
  have hc : ∀ i, theta_transformation_law X (𝒢 i) := h i₀
  have hβ : Mri_100.compatible_ring_filtrations (X.h 1) (X.f 1) := (compatible_pair_at X 1).symm
  obtain ⟨η, hη, nonneg_of_nonneg_on_cuts⟩ := exists_valued_chart_maps hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_arg_12635, integrable_point_shift_base⟩ := exists_uniform_test_data hM X hη
  obtain ⟨j₂, h_loc_3118, integrable_base_shift_point⟩ := exists_uniform_test_data hM X.exists_dual_coordinate_expansion hε
  obtain ⟨B, hB, h_loc_7283⟩ : ∃ B > 0, isi_100 X.exists_dual_coordinate_expansion.equivariant_pairing_2 + ε + (p + 1) / 2 * isi_100 (X.exists_dual_coordinate_expansion.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, h_loc_1054, j, hj, j', hj', θ', h_loc_10794, mab_100⟩ := exists_weighted_pair_approximation hM (prime_field_projective_points p K) (lift_projective_values p X.change_box_modulus) (compatible_filtration_pairs_of_equivariant X)
    hβ (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_arg_12635 h_loc_3118)
  obtain ⟨Φ₀, h_mem_2415, h_loc_21165, -, h_arg_2086⟩ := integrable_point_shift_base j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_loc_1054) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, h_arg_12433, -⟩ := integrable_base_shift_point j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_loc_1054) θ' h_loc_10794
  obtain ⟨Φ, D, cut, small⟩ := nonneg_of_nonneg_on_cuts Φ₀
  refine ⟨Φ, Ψ, uniform_test_bounds_mono (cut.der_100 0 h_arg_2086) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [local_derivation_defect_le_add (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.scaled_pairing_sub_quad_le fun k => local_height_pair_of_theta_law (h i k), derivation_defect_nonpos_of_theta h_loc_21165 (hc i)]
    · linarith [cut.scaled_pairing_sub_quad_le fun k => theta_local_height_conditions (h i k) 2, derivation_defect_nonpos h_loc_21165 (hc i)]
  have hd : dist ((core_of_compatible_pair p X.adj_100 j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.H₀, h_mem_2415, matrix_action_zero_1 hM X, EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.H₀, hΨ, matrix_action_value_zero hM X hβ]
    exact mab_100
  set c := core_of_compatible_pair p X.adj_100 j' 0 ϱ
  set u := a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint
  set w := a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig
  have hn : isi_100 u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [integral_test_invariant_1 a (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint, equivariant_filtration_estimate_1 Ψ]) hε.le
  rw [← bilinear_form_invariant_1 a (residue_elementary_transform p 0 1), cut.sig hc (derivation_defect_nonpos_of_theta h_loc_21165 X.theta_transformation_refl)]
  linarith [bilinear_form_le_adjoint c (compatible_core_weighted_matrix_1 X.adj_100 j' 0 ϱ (elementary_transform_adjoint h_arg_12433 (hc i₀))) w, matrix_family_pairing_comm u Φ₀.sig,
    pairing_sub_le_dist_mul_norm u (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit w) Φ₀.sig, matrix_family_pairing_comm u (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit w), mul_le_mul_of_nonneg_left hd
    (matrix_norm_nonneg u), cut.bilinear_le_adjoint_transform (fun i => elementary_transform_adjoint h_arg_12433 (hc i)) Φ₀.sig]

theorem exists_dual_filtration_families (hM : M.paired_integrals_eq_diagonal = 1) (d : EquivariantSubobjectMap a b) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
    (hX : d.PrescribedLocalFactors X X') (z : N.F) (hz : Mri_100.weighted_witt_matrix_condition X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFiltrationFamily X ε) (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε), (∀ Z, Φ.AlgebraicCoordinateData ε Z) ∧ (∀ Y, Φ.RelationTerm ε Y) ∧ (∀ Z, Ψ.AlgebraicCoordinateData ε Z) ∧
      (∀ Y, Ψ.RelationTerm ε Y) ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) z - ε ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := map_vector_covector_spaces hX
  have ho := X'.compatible_vector_covector_pair
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨h_loc_3802, off⟩ := measure_preserving_pair_estimate hM (compatible_filtration_pairs_of_equivariant X) (compatible_pair_at X 1).symm _ (dual_coordinate_identity X) (0 : K)
    d.toMeasurePreservingSubmoduleMap ho z hz hε
  obtain ⟨j₁, h_arg_12635, integrable_point_shift_base⟩ := exists_uniform_test_data hM X hε
  obtain ⟨j₂, h_loc_3118, integrable_base_shift_point⟩ := exists_uniform_test_data hM X.exists_dual_coordinate_expansion hε
  obtain ⟨θ, hθ, θ', h_loc_10794, hle⟩ := off (max h_loc_3802 (max h_arg_12635 h_loc_3118)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := integrable_point_shift_base _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, h_arg_12433, h_arg_8830, -⟩ := integrable_base_shift_point _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' h_loc_10794
  refine ⟨Φ, Ψ, fun Z => algebraic_coordinate_data_mono (pos Z) hε.le, var, fun Z => algebraic_coordinate_data_mono (h_arg_12433 Z) hε.le, h_arg_8830, ?_⟩
  rw [EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.sig, EquivariantFiltrationFamily.H₀, EquivariantFiltrationFamily.H₀, hΦ, hΨ, matrix_action_zero_1 hM X, matrix_action_value_zero hM X (compatible_pair_at X 1).symm]
  exact hle

end Ari_102.PrimeLocalAnalysis
