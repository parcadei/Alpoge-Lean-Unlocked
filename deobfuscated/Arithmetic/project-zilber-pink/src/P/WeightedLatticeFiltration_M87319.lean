module

public import P.CompactChartDensityGluing_M69642
public import P.DisjointAverageNormDistBounds_M28661
public import P.HypersurfaceStabilizerCondition_M88585

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

def unimodular_coordinate_submodule {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (a : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  int_102.Sub.map (weighted_atlas_transform.symmetric_power_matrix (E.g v) e) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def unimodular_tuple_subspace {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  ⨅ v, unimodular_coordinate_submodule E v (n * s v) e

structure WeightedLatticeFiltration {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (W : ℤ → A.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, A.GeneratedSublattice (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

end com_125
