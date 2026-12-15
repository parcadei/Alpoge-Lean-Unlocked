module

public import P.PeriodUniformization_M53389
public import P.AdjointRelationOfTraceSqEq_M13756

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)

def residue_pair_measure_1 (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → characteristic_locus → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.homogeneous_mem_span_of_degree_gt S n b fun ω α => row_transvection E i j (s : ZMod (p ^ n)) α ω

def projective_weighted_value (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def residue_error_bound (pair_indexed_matrix T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + k ^ 2 * exists_uniform_approximation_exponent (8 * card * τ) (3 * T ^ 2))

end com_125
