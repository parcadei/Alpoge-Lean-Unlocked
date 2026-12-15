module
public import P.DepthLeExplicitBound_M14348

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open MeasureTheory Set
open scoped ENNReal

theorem measurable_depth {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (depth_antitone hm μ).measurable

end com_125.ValuativeRankOneBounds
