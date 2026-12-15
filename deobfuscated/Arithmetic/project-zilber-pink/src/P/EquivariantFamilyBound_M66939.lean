module
public import P.LocalMeanSquareBound_M94726
public import P.NonnegativeFamilyBoundZero_M69694

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

theorem equivariant_family_bound (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (θ : ℝ≥0) {E E' : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E E')) :
    PrimeLocalAnalysis.mat_100 W θ (sum_filtration_increments S n a E ⊞₂ sum_filtration_increments S n c E') =
      sum_filtration_increments S n (fun i μ => a i μ - θ) E ⊞₂ sum_filtration_increments S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [PrimeBilinearForms.sum_filtration_increments_zero, box_zero_eq_top]
    exact PrimeBilinearForms.local_mean_square_zero_2 S θ
  | succ j => exact PrimeBilinearForms.sum_filtration_increments_succ S ha hc θ hE

end com_125.Cone
