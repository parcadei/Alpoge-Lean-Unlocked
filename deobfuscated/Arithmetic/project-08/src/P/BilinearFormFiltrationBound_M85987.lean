module

public import P.MeasureConditionOfPerfectResidue_M97127
import P.MatrixActionSmul_M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {a₂ : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open EquivariantVectorCovectorFamily PrimeMeasureBounds_5

theorem residue_transform_coordinate_zero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    indexed_coordinate_functional p 2 ((exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)).1 (projective_line_vector_1 s)) = 0 := by
  have h₀ : (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)).1 (e p 0) = e p 0 := reindex_fixes_basis_outside_range subsequence_embedding _ zero_not_mem_range_embedding
  have h₁ : (exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := reindex_apply_rescale subsequence_embedding (residue_elementary_transform p 0 n) (e p 0)
    simpa using this
  have h₂ : indexed_coordinate_functional p 2 (e p (n + 1)) = 0 := by
    rw [coordinate_functional_apply_basis, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [projective_line_vector_1, h₀, h₁, h₂]

theorem exists_kernel_vector_chart_ne_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) (h : indexed_coordinate_functional p 2 v = 0) :
    ∃ j, indexed_coordinate_functional p 2 (e p j) = 0 ∧ chart_of_coordinates v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 wed_100
  refine ⟨j, ?_, ?_⟩
  · rw [coordinate_functional_apply_basis, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [chart_of_coordinates_comm, basis_eq_coordinate_functional]

theorem bilinear_form_filtration_bound (X : EquivariantVectorCovectorFamily a) {A : M.Sub Unit}
    (hA : ∀ v ψ, indexed_coordinate_functional p 2 v = 0 → etale_chart_condition p ψ → ψ v ≠ 0 → Mri_100.filtration_pair_compatible_1 (X.F v) (X.H ψ) A) {v : finite_coordinate_space p}
    (wed_100 : v ≠ 0) (h : indexed_coordinate_functional p 2 v = 0) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (X.F v) = 0 ∧ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top A) (X.H (chart_of_coordinates v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := exists_auxiliary_of_orbit_approximation wed_100
  obtain ⟨j, hj, h₂⟩ := exists_kernel_vector_chart_ne_zero wed_100 h
  exact ⟨(X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.character_separation_of_nonvanishing (.inr (coordinate_functional_condition 2)) hA hj (etale_chart_of_ne_zero wed_100) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantVectorCovectorFamily a₂} (Φ : EquivariantFiltrationFamily X 0)
variable {i : AdmissibleActionHom a a₂} (hΦ : Φ.Num_100 i) {z : M.F} (h₀ : matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, indexed_coordinate_functional p 2 v = 0 → matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (X.F v) = 0)
include hΦ h₀ hz
theorem bilinear_prime_power_nonneg {n : ℕ} (hn : n ≠ 1) : 0 ≤ matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (Φ.H (e p n)) := by
  set g := exists_reindex_transcendence_basis p subsequence_embedding (residue_elementary_transform p 0 n) with hg
  have back : a₂.adjoint_sub_eq_smul_imaginary_unit g (i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z)) = i.adjoint_sub_eq_smul_imaginary_unit z := by
    rw [← i.map_action_1, ← AdmissibleSubobjectAction.action_mul_apply_1, mul_inv_cancel, AdmissibleSubobjectAction.unit_action_apply]
  have move : ∀ x, matrix_family_bilinear_form x (i.adjoint_sub_eq_smul_imaginary_unit (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z)) = matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) (a₂.adjoint_sub_eq_smul_imaginary_unit g x) := fun x => by
    rw [← bilinear_form_invariant_1 a₂ g, back, matrix_family_pairing_comm]
  have h := hΦ.1 (a.adjoint_sub_eq_smul_imaginary_unit g⁻¹ z) (((compatible_pair_at X 0).filtration_split_iff _).2 ?_)
  · rw [move, Φ.dual_equivariant _ _ (exponent_ne_zero_1 0), residue_transform_basis_swap, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.equivariant_on_nonzero _ _ (basis_add_smul_ne_zero s)]
      exact hz _ (by simpa using basis_add_smul_ne_zero s) (residue_transform_coordinate_zero hn s)
  · rw [matrix_family_pairing_comm, move, matrix_family_pairing_comm _ (X.h 0), move, reindex_fixes_origin, reindex_fixes_origin_1, h₀, hz _ (exponent_ne_zero_1 0) (by simp), add_zero]
theorem bilinear_block_diagonal_nonneg : 0 ≤ matrix_family_bilinear_form (i.adjoint_sub_eq_smul_imaginary_unit z) Φ.block_diagonal_adjoint := by
  have hb : 0 ≤ matrix_family_bilinear_form Φ.b (i.adjoint_sub_eq_smul_imaginary_unit z) := Φ.exists_coordinate_basis_extension.pairing_lower_bound <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (bilinear_prime_power_nonneg Φ hΦ h₀ hz hn).trans_eq (matrix_family_pairing_comm _ _)
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  rwa [matrix_family_bilinear_form_smul_right, h₀, mul_zero, add_zero, matrix_family_pairing_comm]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureDistribution
