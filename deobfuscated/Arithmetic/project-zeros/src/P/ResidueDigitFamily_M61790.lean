module
public import P.IndepProjectiveWeightBound_M73815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

def residue_digit_family_1 {r n : ℕ} (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : characteristic_locus → Fin (r + 1) → ZMod p :=
  fun ω α => admissible_ray_of_local_bounds p j (Z ω α)

def indexed_majorant (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def marked_fiber_transform (D : CommonMeasureFamily W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : characteristic_locus → Fin (r + 1) → ZMod p) : marked_geometric_fiber → W.M.F
  | none => prime_power_fiber_scaling_finset_sum Finset.univ fun i => D.indicator_transform_at_six (com_125.mat_100 p (γ (Fin.rev i))) fun ω => e ω i
  | some u => prime_power_fiber_scaling_finset_sum Finset.univ fun i => D.indicator_transform_at_six (com_125.mat_100 p (γ i)) fun ω => exists_unique_power_series_lift (u : ZMod p) (e ω) i

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ResidueAverages
