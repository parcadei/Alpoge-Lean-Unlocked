module

public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.FiniteFiberMapEqModification_M81457
public import P.IterateEqOfFiltrationAgreement_M18613

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime]
theorem inv_prime_pow_ne_zero (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def core_of_compatible_pair {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : weighted_atlas_transform.CoreHypotheses M :=
  (exists_cell_measure_of_steps h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose
def local_sq_error_cutoff_estimate (e : weighted_atlas_transform.CoreHypotheses M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure CutoffFiltrationCompatibility (e c : weighted_atlas_transform.CoreHypotheses M) (cs : ℤ → weighted_atlas_transform.CoreHypotheses M) : Prop where
  the_104 : Mri_100.weighted_witt_matrix_condition e.z e.z' c.z ∧ Mri_100.weighted_witt_matrix_condition e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ local_sq_error_cutoff_estimate e m = (cs m).z.step t ⊓ local_sq_error_cutoff_estimate e m ∧
    c.z'.step t ⊓ local_sq_error_cutoff_estimate e m = (cs m).z'.step t ⊓ local_sq_error_cutoff_estimate e m
structure CompatibleFiltrationPairs (α α' β β' : M.F) : Prop where
  sum_eq_zero_1 : Mri_100.compatible_ring_filtrations α α'
  pair_compatible : Mri_100.compatible_ring_filtrations β β'
  the_104 : Mri_100.weighted_witt_matrix_condition α α' β ∧ Mri_100.weighted_witt_matrix_condition α α' β'

end Ari_102.PrimeLocalAnalysis
