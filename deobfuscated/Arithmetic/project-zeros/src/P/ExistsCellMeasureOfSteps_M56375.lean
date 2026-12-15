module

public import P.NormKroneckerEqMul_M25147
import P.SquareIntegrableOfLevelCells_M64333
import P.ExistsCellMeasureOfSteps_M86611

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem Pai_100.exists_cell_measure_of_steps {J : Type} [Countable J] {x x' : J → Mri_100 L} (h : Pai_100 x x') :
    ∃ C : Fin_102 (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, filtration_pair_compatible_1 (x j) (x' j) S) → C.filtration_pair_compatible_1 S :=
  MeasureIdeals.exists_cell_measure_of_steps h
theorem Pai_100.exists_additive_lp_isometry {J : Type} [Fintype J] {x x' : J → Mri_100 L} (h : Pai_100 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (norm_kronecker_eq_mul : Lp ℝ 2 ν → Mri_100 L), Isometry norm_kronecker_eq_mul ∧
      (∀ f g, norm_kronecker_eq_mul (f + g) = norm_kronecker_eq_mul f ⊞₂ norm_kronecker_eq_mul g) ∧ (∀ (c : ℝ≥0) f, norm_kronecker_eq_mul ((c : ℝ) • f) = c • norm_kronecker_eq_mul f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ norm_kronecker_eq_mul f = x j ∧ norm_kronecker_eq_mul (-f) = x' j) ∧
      (∀ f, (norm_kronecker_eq_mul f).exists_computable_theta_level = ν.map f) ∧
      ∀ S, (∀ j, filtration_pair_compatible_1 (x j) (x' j) S) → ∀ f, filtration_pair_compatible_1 (norm_kronecker_eq_mul f) (norm_kronecker_eq_mul (-f)) S := by
  obtain ⟨C, hc, hk⟩ := MeasureIdeals.exists_cell_measure_of_steps h
  refine ⟨C.ν, inferInstance, C.norm_kronecker_eq_mul, C.isometry_function_embedding, C.second_derivative_add, fun c f => C.kronecker_norm_nonneg_smul c f,
    fun j => ExtendedMeasureBounds.exists_lp_representative_with_opposite_values C (measurable_pi_apply j) (hc j), C.kronecker_distribution_eq_map,
    fun S hS f => (C.com_101 S).1 (hk S hS) f⟩
theorem exists_ltwo_coordinate {J : Type} {x x' : J → Mri_100 L} (C : Fin_102 (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.norm_kronecker_eq_mul f = x j ∧ C.norm_kronecker_eq_mul (-f) = x' j :=
  ExtendedMeasureBounds.exists_lp_representative_with_opposite_values C (measurable_pi_apply j) (h j)
end Mri_100

end Ari_102
