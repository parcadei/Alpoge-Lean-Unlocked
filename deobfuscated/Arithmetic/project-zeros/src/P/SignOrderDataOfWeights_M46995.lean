module
public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def sign_order_data_of_weights (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in ima_100 p, ∑ i : Fin (r + 1), ((com_125.Cone.fin_112 N ω j μ : ℝ) * lie_representation_of_adjoint_generation r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂rea_101 p

def interval_sign_data (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : SignOrderData r :=
  fun i => com_125.Cone.pri_103 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • recursive_weight_bound U)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
