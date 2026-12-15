module
public import P.ErrorBoundTransform_M77087
public import P.PrimeIdealExtensionStep_M75466
public import P.PrimeIdealExtensionStep_M92068
public import P.IntCastInjectiveOfSevenLe_M09124
public import P.ProjectiveVectorCompatible_M81003

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime]

theorem error_transform_integral_identity (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * error_bound_transform k f μ ∂rea_101 p) -
        (k : ℝ) ^ 2 * (∫ μ, (error_bound_transform k f μ : ℝ) ^ 2 ∂rea_101 p + ∫ μ, ((f - error_bound_transform k f) μ : ℝ) ^ 2 ∂rea_101 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (error_bound_transform k f μ : ℝ) - f μ) :=
  MeasuredLinearIndependence.squared_error_integral_eq k hf

variable {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

theorem supported_indicator_estimate {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_1289 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂))
    (s : ℤ) :
    dist (int_109 p (polynomial_point_condition.prime_ideal_extension_step k) (fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  MeasuredLinearIndependence.supported_prime_profile_bound D hk hkp hf hfμ hhi h_mem_1289 he s

omit [W.IsDense] in
theorem projective_interpolation_eq {k : ℕ} (hkp : k ≤ p) (E : weighted_atlas_transform.Data_1 W.M k)
    (hg : ∀ v, E.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).exi_113 ((s : padic_matrix_set_transform p), 1) = int_109 p (polynomial_point_condition.prime_ideal_extension_step k) E.z s :=
  (diagonal_fiber_identity p (polynomial_point_condition.fin_three_cast_injective_1 (padic_matrix_set_transform p) p hkp) W.mass E
    (fun v => (hg v).trans (polynomial_point_condition.translation_eq_projective_point_matrix (padic_matrix_set_transform p) v)) s).symm

omit [W.IsDense] in
theorem matrix_transform_relation (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : weighted_atlas_transform.Data_1 W.M k)
    (hg : ∀ v, E.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).exi_113 ((s : padic_matrix_set_transform p), 1)) (c.exi_102 (int_109 p (polynomial_point_condition.prime_ideal_extension_step k) x s)) ≤
      ∑ v, dist (E.z v) (c.exi_102 (x v)) := by
  have hc := polynomial_point_condition.fin_three_cast_injective_1 (padic_matrix_set_transform p) p hkp
  have h : c.exi_102 (int_109 p (polynomial_point_condition.prime_ideal_extension_step k) x s) = int_109 p (polynomial_point_condition.prime_ideal_extension_step k) (fun v => c.exi_102 (x v)) s :=
    (hom_of_submodule_bounds p hc c.φ (c.eta_100 Unit) x s).symm
  rw [projective_interpolation_eq hkp E hg s, h]
  exact dist_interpolate_int_le_sum p hc _ _ s

end com_125
