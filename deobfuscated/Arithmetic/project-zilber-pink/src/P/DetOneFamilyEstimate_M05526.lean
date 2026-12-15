module
public import P.ExistsWeightApproximation_M98102
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.EqOfRatioCoordinates_M20194
public import P.FinitePointModificationCongr_M12300
public import P.DistNormalizeLeOfZero_M88122
public import P.DistNormalizedEqAbsShift_M03228
public import P.DeterminantOneFamilyBound_M40297

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem det_one_family_estimate (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.GeneratedFunctionAlgebra ω)
    (hc : w.extension_set_of_finset ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * (p.1 : 𝓞 L) + exists_factorial_unit_threshold_of_std v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (h_le_6175 : 1 ≤ Hn) (exh_100 : Real.log Hn ≤ S) (h_loc_19600 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.extension_set_of_finset * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.hol_101 δ fun P => ∀ hP : P ∈ w.GermExpressionBound, ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, matrix_pair_value (w.ι P hP) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
        (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : prime_field_alg_closure P) → ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
          dist (w.dist_le_of_rare_residue_error P x) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  exact LogarithmicDensity.determinant_one_family_bound w ω hS hω hc hδ hδ₁ exists_factorial_unit_threshold_of_std dif_105 hap hH hp hoff h_le_6175 exh_100 h_loc_19600 hy hρ hB
    hΛ

end com_125.Field.Quantitative_1
