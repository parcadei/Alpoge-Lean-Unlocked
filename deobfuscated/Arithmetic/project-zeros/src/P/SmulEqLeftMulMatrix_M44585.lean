module

public import P.FrameDistSqEqIntegral_M53332
public import P.MatrixFamilyPairingComm_M10674
import P.IntegrableMulOnFundamentalInterval_M68411

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem hadamard_space_projective_chain : Had_100 (Mri_100 L) := IntegralBounds_1.hadamard_space_projective_chain

instance : Had_100 (Mri_100 L) := hadamard_space_projective_chain

theorem weighted_scale_one (x : Mri_100 L) : eval_weighted_homogeneous_scale 1 x = x := IntegralBounds_1.weighted_scale_one x

theorem weighted_scale_mul (s t : ℝ≥0) (x : Mri_100 L) : eval_weighted_homogeneous_scale (s * t) x = eval_weighted_homogeneous_scale s (eval_weighted_homogeneous_scale t x) :=
  IntegralBounds_1.weighted_scale_mul s t x

theorem weighted_scale_zero (x : Mri_100 L) : eval_weighted_homogeneous_scale 0 x = const 0 := IntegralBounds_1.weighted_scale_zero x

theorem dist_scale (t : ℝ≥0) (x y : Mri_100 L) : dist (eval_weighted_homogeneous_scale t x) (eval_weighted_homogeneous_scale t y) = t * dist x y :=
  IntegralBounds_1.dist_scale t x y

theorem dist_scale_same (s t : ℝ≥0) (x : Mri_100 L) :
    dist (eval_weighted_homogeneous_scale s x) (eval_weighted_homogeneous_scale t x) = |(s:ℝ) - t| * dist x (const 0) :=
  IntegralBounds_1.dist_scale_same s t x

instance : MetricCone (Mri_100 L) where
  zero := const 0
  smul := eval_weighted_homogeneous_scale
  one_smul := weighted_scale_one
  mul_smul := weighted_scale_mul
  zero_smul' := weighted_scale_zero
  dist_smul_smul_1 := dist_scale
  measure_lower_bound := dist_scale_same

theorem zero_eq_mk_zero : (0 : Mri_100 L) = const 0 := rfl

theorem smul_eq_left_mul_matrix (t : ℝ≥0) (x : Mri_100 L) : t • x = eval_weighted_homogeneous_scale t x := rfl

theorem zero_step (a : ℝ) : (0 : Mri_100 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem smul_step_bounds {t : ℝ≥0} (ht : t ≠ 0) (x : Mri_100 L) (a : ℝ) : (t • x).step a = x.step (a / t) :=
  scaled_filtration_step_1 ht x a

open MetricCone
def compatible_ring_filtrations (x x' : Mri_100 L) : Prop := x ⊞₂ x' = 0
def filtration_pair_compatible_1 (x x' : Mri_100 L) (S : L) : Prop := matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x' = 0
def weighted_witt_matrix_condition (x x' z : Mri_100 L) : Prop := ∀ a, filtration_pair_compatible_1 x x' (z.step a)
structure Pai_100 {J : Type} (x x' : J → Mri_100 L) : Prop where
  adj_100 : ∀ j, compatible_ring_filtrations (x j) (x' j)
  the_104 : ∀ i j, weighted_witt_matrix_condition (x i) (x' i) (x j) ∧ weighted_witt_matrix_condition (x i) (x' i) (x' j)
end Mri_100

end Ari_102
