module
public import P.FlatUltrafilterModel_M04735
public import P.PolynomialExpressionBoundMapOfMonomial_M23163

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

def pri_103 (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def homogeneous_mem_span_of_degree_gt {σ : Type} [Fintype σ] (S : DerivationEmbeddingInvariance D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : characteristic_locus → σ → ZMod (p ^ n)) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n (a α) fun ω => E ω α

def sum_100 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (b i))

def paired_integrals_eq_diagonal (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (a i))

def subspace_comparison (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a i)) (com_125.mat_100 p (b i))

def projective_residue_weight (S : DerivationEmbeddingInvariance D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  scaled_pair_sum (sum_filtration_increments S n a) (sum_filtration_increments S n c) E₁ E₂ v

end com_125.Cone
