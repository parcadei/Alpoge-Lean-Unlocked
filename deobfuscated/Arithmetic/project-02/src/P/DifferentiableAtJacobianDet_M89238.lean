module

public import P.ProjectiveImageCriterion_M17294
public import P.GeneralPosition_M90956

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def integer_matrix_condition_4 [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def weighted_matrix_bound_1 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  Fin_101.eta_100 (matrix_subspace v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def differentiable_at_jacobian_det (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, weighted_matrix_bound_1 v y β b

theorem integral_matrix_block_compatibility (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : matrix_subspace v U = int_102.Sub.is_unit_of_specialized_block_matrix (cast_int_matrix K v) U :=
  (Fin_101.column_gradient_estimate (cast_int_matrix K v) U).symm

def matrix_scale_bound (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def indexed_level_subspace {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end Ari_102
