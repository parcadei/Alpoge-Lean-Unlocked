module

public import P.MeasureConditionOfPerfectResidue_M97127
public import P.ExistsDerivativeOfVanishing_M92897
import P.HomogeneousZeroOfLinearTests_M27065
import P.CardOnePointTriple_M16222
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureOperators PrimeMeasureBounds_5

section branch_index_type
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : EquivariantVectorCovectorFamily a}
theorem compatible_filtration_pairs_of_equivariant (X : EquivariantVectorCovectorFamily a) : CompatibleFiltrationPairs (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.adj_100, PrimeMeasureBounds_5.compatible_pair_at X 1, PrimeMeasureOperators.local_height_zero_left X 1, PrimeMeasureOperators.local_height_zero_right X 1⟩
theorem theta_local_height_conditions (h : theta_transformation_law G X) (i : ℕ) : X.local_height_condition_on_valuation_subring 0 (G.f i) ∧ X.local_height_condition_on_valuation_subring 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.weighted_condition_of_kernel_or_span (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 i) (.inl (by simp; omega)),
    h.weighted_matrix_of_theta_law (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition i) (.inl (by simp; omega))⟩
theorem local_height_pair_of_theta_law (h : theta_transformation_law G X) : X.local_height_condition_on_valuation_subring 0 G.V ∧ X.local_height_condition_on_valuation_subring 0 G.V' :=
  ⟨X.adj_100.weighted_matrix_condition_add_2 (theta_local_height_conditions h 0).1 (theta_local_height_conditions h 1).1,
    X.adj_100.weighted_matrix_condition_add_2 (theta_local_height_conditions h 0).2 (theta_local_height_conditions h 1).2⟩
theorem local_derivation_defect_le_add (G : EquivariantVectorCovectorFamily a) (y : M.F) :
    local_derivation_defect (G.f 1) (G.h 1) y ≤ local_derivation_defect (G.f 0) (G.h 0) y + local_derivation_defect G.V G.V' y := by
  rw [local_derivation_defect, local_derivation_defect, local_derivation_defect, PrimeMeasureOperators.filtration_one_eq_sum, PrimeMeasureOperators.first_step_eq_sum]
  linarith [pairing_box_add_of_opposite y (G.h 0) G.V, pairing_box_add_of_opposite y (G.f 0) G.V']
theorem map_vector_covector_spaces {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : d.PrescribedLocalFactors X X') :
    d.adjoint_sub_eq_smul_imaginary_unit X.V = X'.V ∧ d.adjoint_sub_eq_smul_imaginary_unit X.V' = X'.V' := by
  have hf i : d.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.f i) = X'.f i := (h.F (exponent_ne_zero_1 i)).symm
  have hh i : d.toMeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit (X.h i) = X'.h i := (h.H (coordinate_functional_condition i)).symm
  refine ⟨(map_sum_of_pairing_le _ ?_).trans ?_, (map_sum_of_pairing_le _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.residue_eq, X'.residue_eq, X.residue_identity, X'.residue_identity, le_refl] <;> rfl

end branch_index_type

theorem dual_coordinate_identity (X : EquivariantVectorCovectorFamily a) (t : OnePoint K) :
    Mri_100.weighted_witt_matrix_condition X.V X.V' ((scalar_extension_of_values X.change_box_modulus).exi_113 t) := by
  rw [scalar_extension_residue_value]
  exact weighted_condition_finite_modification p (prime_field_projective_points p K) (lift_projective_values p X.change_box_modulus) t X.compatible_vector_covector_pair
    (forall_prime_representatives (P := fun v => Mri_100.weighted_witt_matrix_condition X.V X.V' (lift_projective_values p X.change_box_modulus v)) fun s => by
      rw [apply_projective_representative]; exact (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1)

variable {X G : EquivariantVectorCovectorFamily a} {ε : ℝ} {Φ : EquivariantFiltrationFamily X ε}
theorem algebraic_coordinate_data_mono {η η' : ℝ} {Z : M.F} (h : Φ.AlgebraicCoordinateData η Z) (le : η ≤ η') : Φ.AlgebraicCoordinateData η' Z := fun int_109 =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (matrix_norm_nonneg Z)) _).trans (h int_109)
theorem uniform_test_bounds_mono {η η' : ℝ} (h : Φ.UniformTestBounds η) (le : η ≤ η') : Φ.UniformTestBounds η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (matrix_norm_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem initial_norm_le_pairing_add (Φ : EquivariantFiltrationFamily X ε) : isi_100 Φ.H₀ ≤ isi_100 X.equivariant_pairing_2 + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem base_integral_test_le_reference (Φ : EquivariantFiltrationFamily X ε) : isi_100 Φ.b ≤ isi_100 Φ.H₀ := Φ.exists_coordinate_basis_extension.sequence_limit_norm_le_initial
theorem equivariant_filtration_estimate_1 (Φ : EquivariantFiltrationFamily X ε) : isi_100 Φ.block_diagonal_adjoint ≤ isi_100 X.equivariant_pairing_2 + ε + (p + 1) / 2 * isi_100 (X.f 0) := by
  have exi_200 : isi_100 Φ.block_diagonal_adjoint ≤ isi_100 Φ.b + isi_100 ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [isi_100, EquivariantFiltrationFamily.block_diagonal_adjoint] using dist_translate_scaled_sum Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [gauss_valuation_smul, X.adj_100.witt_matrix_residue_comparison] at exi_200
  push_cast at exi_200
  linarith [base_integral_test_le_reference Φ, initial_norm_le_pairing_add Φ]

section Pos
variable (hΦ : ∀ Z, Φ.AlgebraicCoordinateData 0 Z)
include hΦ
theorem local_derivation_defect_nonpos {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (h : X.local_height_condition_on_valuation_subring 0 n ∧ X.local_height_condition_on_valuation_subring 0 n')
    (star : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (X.F (projective_line_vector_1 s))) : local_derivation_defect n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) n + matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.filtration_split_iff _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [local_derivation_defect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem derivation_defect_nonpos (hc : theta_transformation_law X G) : local_derivation_defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  local_derivation_defect_nonpos hΦ (PrimeMeasureBounds_5.compatible_pair_at G 2) (theta_local_height_conditions hc.symm 2) fun s =>
    hc.weighted_condition_of_kernel_or_span (coordinate_functional_condition 2) (by simp) (basis_add_smul_ne_zero s) (.inl (by cases s <;> simp [projective_line_vector_1]))
theorem derivation_defect_nonpos_of_theta (hc : theta_transformation_law X G) : local_derivation_defect G.V G.V' Φ.H₀ ≤ 0 :=
  local_derivation_defect_nonpos hΦ G.compatible_vector_covector_pair (local_height_pair_of_theta_law hc.symm) fun s => (hc.weighted_conditions_of_theta_law s).2.1

end Pos

theorem elementary_transform_adjoint {Ψ : EquivariantFiltrationFamily X.exists_dual_coordinate_expansion ε} (hΨ : ∀ Z, Ψ.AlgebraicCoordinateData 0 Z) (hc : theta_transformation_law X G) :
    G.local_height_condition_on_valuation_subring 0 (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) Ψ.block_diagonal_adjoint) := by
  have k := (Ψ.local_height_succ hc.exists_dual_coordinate_expansion (derivation_defect_nonpos hΨ hc.exists_dual_coordinate_expansion) 0).2
  simp only [EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring, zero_add, derivation_lift_fst, associated_family_apply] at k
  have k' := PrimeMeasureBounds_5.weighted_condition_group_action a (residue_elementary_transform p 0 1) k
  rw [PrimeMeasureOperators.elementary_transform_swap_1, PrimeMeasureOperators.elementary_transform_swap, Equiv.swap_apply_right] at k'
  exact k'.symm

end Ari_102.PrimeLocalAnalysis.HadamardConeMeasures
