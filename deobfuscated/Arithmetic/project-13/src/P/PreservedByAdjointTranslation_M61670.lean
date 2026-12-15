import P.AdBracketEigenvalueAdd_M17587
import P.MinimalPrimeEqKerAeval_M07202

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101.FiniteSetMeasure_6 (tendsto_log_height tendsto_log_int_div_scale eventually_weighted_exp_le ultrafilter_scale_vanishing
  scaled_coordinates_and_bound
  joint_law_smul_1 projective_condition_int_smul)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaled_index_value (R : UltrafilterScale) (τ : ι → ℝ≥0) : NormalizedWeightCoordinates dep → ℕ → ℝ
  | (β, false) => fun i => τ (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * R.J i
  | (_, true) => R.ultrafilter_scale_value

variable {dep} {R : UltrafilterScale} {τ : ι → ℝ≥0} {Z : NormalizedWeightCoordinates dep → prime_residue_family} {y : ι → prime_measure_index_1}

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.prime_residue_bounds Z (scaled_index_value dep R τ))
  (hy : BoundedAdjointLattice R τ y)
include hn hd hτ h

end w_arith.G
