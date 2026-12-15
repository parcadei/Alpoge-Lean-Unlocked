module
public import P.ProjectiveWeightedValue_M69870
public import P.PairedIntegralsEqDiagonal_M44762

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

def reduce_projective_integer (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def combine_residue_coordinates {p n : ℕ} {I : Type} (E : I → characteristic_locus → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : characteristic_locus → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def profile_pair_integral (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.paired_integrals_eq_diagonal p n (b j) +
    ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p fun μ => b i m μ - b j m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.paired_integrals_eq_diagonal p n (b α)

end com_125.Field
