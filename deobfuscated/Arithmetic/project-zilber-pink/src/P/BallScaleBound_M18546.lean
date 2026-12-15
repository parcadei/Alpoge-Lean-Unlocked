module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def FiniteSetWithZeroAndFinset.finite_ball_bound (g : FiniteSetWithZeroAndFinset) (L : ℕ) : ℝ := Real.exp (L * g.η)

def FiniteSetWithZeroAndFinset.ball_scale_bound (g : FiniteSetWithZeroAndFinset) (L : ℕ) : ℝ := g.β * g.finite_ball_bound L

end com_125
