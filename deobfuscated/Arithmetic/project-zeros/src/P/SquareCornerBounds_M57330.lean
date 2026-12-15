module

public import P.EstimateAddLimitLeTranslate_M74262

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] (Λ : ThresholdIndexedPath K) {M : Fin_101.{0} K}

def SaturatedSiegelFamilyData.at (𝔟 : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s))
def SquareCornerBounds (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (ε : ℝ) : Prop :=
  𝔟.polynomial_measure_principle ∧ ∀ s, Con_101.is_term_conditional_prod (x s) (𝔟.at Λ f s) ≤ ε
def projective_family_condition_1 (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, SquareCornerBounds Λ x f 𝔟 ε
def IterateGrowthBounds (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) : Type := {x : OnePoint K → M.Sub Unit // projective_family_condition_1 Λ x}

namespace IterateGrowthBounds
variable {Λ}
instance : PartialOrder (IterateGrowthBounds Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : IterateGrowthBounds Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem polynomial_measure_at_level {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (f : ℕ) : projective_family_condition_1 Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (Con_101.controlled_product_self _).trans_le hε.le⟩
def gen (Λ : ThresholdIndexedPath K) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : IterateGrowthBounds Λ M := ⟨_, polynomial_measure_at_level h f⟩
def exi_111 (x : IterateGrowthBounds Λ M) : ℝ := Fin_101.eta_100 (x.1 OnePoint.infty)
def coefficient_bound_of_algebraic_independence (x : IterateGrowthBounds Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (_ : SquareCornerBounds Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f)
def _root_.Ari_102.weighted_atlas_transform.SaturatedSiegelFamilyData.backward_orbit_weight_1 (𝔟 : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.estimate_of_single_depth_weight (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) / Λ.Q f
end IterateGrowthBounds
end weighted_atlas_transform
end Ari_102
