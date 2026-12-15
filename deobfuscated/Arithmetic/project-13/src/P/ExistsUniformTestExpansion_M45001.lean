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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators PrimeMeasureBounds_5 HadamardConeMeasures
variable [IsAlgClosed K]
theorem exists_uniform_test_expansion (hM : M.paired_integrals_eq_diagonal = 1) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantVectorCovectorFamily a)
    (h : ∀ i k, theta_transformation_law (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFiltrationFamily (𝒢 i₀) ε) (Ψ : EquivariantFiltrationFamily (𝒢 i₀).exists_dual_coordinate_expansion ε), Φ.UniformTestBounds ε ∧ (∀ i, Φ.equivariant_expansion_condition (𝒢 i) ε) ∧
      matrix_family_bilinear_form Ψ.sig Ψ.block_diagonal_adjoint - ε ≤ matrix_family_bilinear_form Φ.sig (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint) := by
  set X := 𝒢 i₀
  have hc : ∀ i, theta_transformation_law X (𝒢 i) := h i₀
  obtain ⟨η, hη, nonneg_of_nonneg_on_cuts⟩ := exists_valued_chart_maps hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_arg_12635, fibre⟩ := exists_uniform_test_data hM X hη
  obtain ⟨j₂, h_loc_3118, h_arg_1858⟩ := exists_uniform_test_data hM X.exists_dual_coordinate_expansion hε
  set B := isi_100 X.exists_dual_coordinate_expansion.equivariant_pairing_2 + ε + (p + 1) / 2 * isi_100 (X.exists_dual_coordinate_expansion.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (matrix_norm_nonneg _) hε)
    (mul_nonneg (by positivity) (matrix_norm_nonneg _))
  obtain ⟨ϱ, h_loc_1054, j, hj, j', hj', θ', h_loc_10794, mab_100⟩ := exists_weighted_pair_approximation (p := p) hM (prime_field_projective_points p K) (lift_projective_values p X.change_box_modulus) (compatible_filtration_pairs_of_equivariant X)
    (compatible_pair_at X 1).symm (forall_prime_representatives fun s => by rw [apply_projective_representative]; exact (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_arg_12635 h_loc_3118)
  obtain ⟨Φ₀, H₀, pos, -, der_100⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_loc_1054) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, h_arg_9457, pos', -, -⟩ := h_arg_1858 j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_loc_1054) θ' h_loc_10794
  rw [← projective_values_lift, ← matrix_action_zero_1 hM, ← matrix_action_value_zero hM, ← H₀, ← h_arg_9457, ← EquivariantFiltrationFamily.sig, ← EquivariantFiltrationFamily.sig] at mab_100
  obtain ⟨Φ, D, cut, small⟩ := nonneg_of_nonneg_on_cuts Φ₀
  refine ⟨Φ, Ψ, uniform_test_bounds_mono (cut.der_100 0 der_100) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.scaled_pairing_sub_quad_le fun k => local_height_pair_of_theta_law (h i k)).trans (derivation_defect_nonpos_of_theta pos (hc i))
    have two := (cut.scaled_pairing_sub_quad_le fun k => theta_local_height_conditions (h i k) 2).trans (derivation_defect_nonpos pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [local_derivation_defect_le_add (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint
    have local_derivation_defect_le : ∀ i, (𝒢 i).local_height_condition_on_valuation_subring 0 u := fun i => elementary_transform_adjoint pos' (hc i)
    have finite_step_measure := bilinear_form_le_adjoint _ (compatible_core_weighted_matrix_1 (p := p) X.adj_100 j' 0 ϱ (local_derivation_defect_le i₀)) (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)
    have exists_eval_growth_lipschitz := pairing_sub_le_dist_mul_norm u ((core_of_compatible_pair p X.adj_100 j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) Φ₀.sig
    have err : isi_100 u * dist ((core_of_compatible_pair p X.adj_100 j' 0 ϱ).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, integral_test_invariant_1]
      exact (mul_le_mul (equivariant_filtration_estimate_1 Ψ) mab_100 dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [matrix_family_pairing_comm u, matrix_family_pairing_comm u] at exists_eval_growth_lipschitz
    rw [cut.sig hc (derivation_defect_nonpos_of_theta pos X.theta_transformation_refl), ← bilinear_form_invariant_1 a (residue_elementary_transform p 0 1)]
    linarith [cut.bilinear_le_adjoint_transform local_derivation_defect_le Φ₀.sig]
theorem exists_dual_filtration_families (hM : M.paired_integrals_eq_diagonal = 1) (d : EquivariantSubobjectMap a b) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b} (hX : d.PrescribedLocalFactors X X')
    (z : N.F) (hz : Mri_100.weighted_witt_matrix_condition X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : EquivariantFiltrationFamily X ε) (Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε), (∀ Z, Φ.AlgebraicCoordinateData ε Z) ∧ (∀ Y, Φ.RelationTerm ε Y) ∧ (∀ Z, Ψ.AlgebraicCoordinateData ε Z) ∧
      (∀ Y, Ψ.RelationTerm ε Y) ∧ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.sig)) z - ε ≤ matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := map_vector_covector_spaces hX
  obtain ⟨h_loc_3802, h_arg_9697⟩ := measure_preserving_pair_estimate hM (compatible_filtration_pairs_of_equivariant X) (compatible_pair_at X 1).symm (scalar_extension_of_values X.change_box_modulus) (dual_coordinate_identity X) (0 : K)
    d.toMeasurePreservingSubmoduleMap (hV ▸ hV' ▸ X'.compatible_vector_covector_pair :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, h_arg_12635, fibre⟩ := exists_uniform_test_data hM X hε
  obtain ⟨j₂, h_loc_3118, h_arg_1858⟩ := exists_uniform_test_data hM X.exists_dual_coordinate_expansion hε
  obtain ⟨θ, hθ, θ', h_loc_10794, le⟩ := h_arg_9697 (max h_loc_3802 (max h_arg_12635 h_loc_3118)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, h_arg_3138, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left h_arg_12635 h_loc_3118)) θ hθ
  obtain ⟨Ψ, h_arg_9457, pos', var', -⟩ := h_arg_1858 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right h_arg_12635 h_loc_3118)) θ' h_loc_10794
  rw [← matrix_action_zero_1 hM, ← matrix_action_value_zero hM, ← h_arg_3138, ← h_arg_9457] at le
  exact ⟨Φ, Ψ, fun Z => algebraic_coordinate_data_mono (pos Z) hε.le, var, fun Z => algebraic_coordinate_data_mono (pos' Z) hε.le, var', le⟩

end Ari_102.PrimeLocalAnalysis
