module
public import P.FiltrationSumTranslate_M92599
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.ExistsScaledComparisonMaps_M34018
public import P.FiniteFiberMapEqModification_M81457

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

def projective_scalar_extension {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : scalar_extension_condition_1 p M :=
  linear_relation_space p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)

def projective_family_weight (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def fin_112 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * projective_weight_sum_2 N fun v => d v m μ / μ.toNNReal

def combine_point_weights (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => com_125.mat_100 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + projective_family_weight N (a - c) m μ) / 2

def aggregate_projective_profiles (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => com_125.mat_100 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - projective_family_weight N (a - c) m μ) / 2

def projective_pair_sum (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in ima_100 p, ((fin_112 N (a - c) m μ : ℝ) ^ 2 - (projective_family_weight N (a - c) m μ : ℝ) ^ 2) ∂rea_101 p

def interval_weight_sequence (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then recursive_weight_bound U else if i = m then (1 - ε) • recursive_weight_bound U else 0

def scale_weight_1 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then recursive_weight_bound U else if i = m then ε • recursive_weight_bound U else 0

variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def theta_scalar_extension (S : DerivationEmbeddingInvariance D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) : scalar_extension_condition_1 p W.M :=
  (N.card : ℝ≥0)⁻¹ • projective_scalar_extension N fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v

end com_125.Cone
