module

public import P.MeasureConditionOfPerfectResidue_M97127
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5

theorem residue_transform_coordinate_zero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    indexed_coordinate_functional p 2 ((exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)).1 (projective_line_vector_1 s)) = 0 := by
  have h₁ : (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using reindex_apply_rescale subsequence_embedding (residue_elementary_transform p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [projective_line_vector_1, h₁, reindex_fixes_basis_outside_range subsequence_embedding _ zero_not_mem_range_embedding, show (2 : ℕ) ≠ n + 1 by omega]

theorem exists_kernel_vector_chart_ne_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) (h : indexed_coordinate_functional p 2 v = 0) :
    ∃ j, indexed_coordinate_functional p 2 (e p j) = 0 ∧ chart_of_coordinates v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 wed_100
  refine ⟨j, ?_, by rwa [chart_of_coordinates_comm, basis_eq_coordinate_functional]⟩
  rw [coordinate_functional_apply_basis, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem bilinear_form_filtration_bound (X : EquivariantVectorCovectorFamily a) {A : M.Sub Unit}
    (hA : ∀ v ψ, indexed_coordinate_functional p 2 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F v) (X.H ψ) A)
    {v : finite_coordinate_space p} (wed_100 : v ≠ 0) (h : indexed_coordinate_functional p 2 v = 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (X.F v) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (X.H (chart_of_coordinates v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := exists_kernel_vector_chart_ne_zero wed_100 h
  have h_ne_41 : indexed_coordinate_functional p j v ≠ 0 := by rwa [chart_of_coordinates_comm, basis_eq_coordinate_functional] at hj
  exact ⟨(X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition 2)) hA h (coordinate_functional_condition j) h_ne_41).1,
    (X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition 2)) hA hj2 (etale_chart_of_ne_zero wed_100) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantVectorCovectorFamily a₂}
  (Φ : EquivariantFiltrationFamily X 0)
variable {i : AdmissibleActionHom a a₂} (hΦ : Φ.Num_100 i) {z : M.F} (h₀ : matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, indexed_coordinate_functional p 2 v = 0 → matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (X.F v) = 0)
include hΦ h₀ hz
theorem bilinear_prime_power_nonneg {n : ℕ} (hn : n ≠ 1) : 0 ≤ matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (Φ.H (e p n)) := by
  set g := exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)
  have back : a₂.adjoint_sub_eq_smul_imaginary_unit g (i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z)) = i.adjoint_sub_eq_smul_imaginary_unit z := by
    rw [i.map_action_1, ← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply]
  have h_loc_20307 : ∀ v ≠ 0, matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z)) (X.F v) = matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (X.F (g.1 v)) :=
    fun v wed_100 => by rw [← back, ← X.equivariant_on_nonzero _ _ wed_100, bilinear_form_invariant_1]
  have hf := h_loc_20307 _ (exponent_ne_zero_1 0)
  rw [reindex_fixes_basis_outside_range subsequence_embedding _ zero_not_mem_range_embedding, hz _ (exponent_ne_zero_1 0) (by simp)] at hf
  have hh : matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z)) (X.h 0) = 0 := by rw [← bilinear_form_invariant_1 a₂ g, back, reindex_fixes_origin_1, h₀]
  have pos := hΦ.1 _ ((compatible_pair_at X 0).weighted_condition_of_is_compl (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [matrix_family_pairing_comm, h_loc_20307 _ (basis_add_smul_ne_zero s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (basis_add_smul_ne_zero s)) (residue_transform_coordinate_zero hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← residue_transform_basis_swap, ← Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), ← back, bilinear_form_invariant_1, matrix_family_pairing_comm]
  simpa using pos
theorem bilinear_block_diagonal_nonneg : 0 ≤ matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) Φ.block_diagonal_adjoint := by
  have hb : 0 ≤ matrix_family_bilinear_form Φ.b (i.adjoint_sub_eq_smul_imaginary_unit z) := Φ.exists_coordinate_basis_extension.pairing_lower_bound ((eventually_gt_atTop 1).mono fun n hn =>
    matrix_family_pairing_comm (i.adjoint_sub_eq_smul_imaginary_unit z) _ ▸ bilinear_prime_power_nonneg Φ hΦ h₀ hz hn.ne')
  have := pairing_box_add_of_opposite (i.adjoint_sub_eq_smul_imaginary_unit z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [matrix_family_bilinear_form_smul_right, h₀, mul_zero, matrix_family_pairing_comm (i.adjoint_sub_eq_smul_imaginary_unit z)] at this
  rw [EquivariantFiltrationFamily.block_diagonal_adjoint]
  linarith

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
