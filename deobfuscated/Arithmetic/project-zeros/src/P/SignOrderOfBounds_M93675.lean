module

public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def sign_order_of_bounds (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def sign_order_of_profiles (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : SignOrderData r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b j μ

def projective_residue_lift {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
