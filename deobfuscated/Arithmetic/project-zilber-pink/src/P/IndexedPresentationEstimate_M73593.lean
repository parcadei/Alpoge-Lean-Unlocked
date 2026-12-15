module
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.PolynomialSumBound_M52273
public import P.IndexedPresentationEstimate_M10356
public import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem IndexedClassPresentation.indexed_presentation_estimate {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.IndexedClassPresentation ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ E (w.conjugate_integer_family β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.IndexedClassPresentation ω n a β X x (e + 4 * exists_uniform_approximation_exponent (τ + τ') T) τ' ε := by
  unfold FlatUltrafilterModel.IndexedClassPresentation at h ⊢
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h le_rfl fun P hP hQ E' hle_121 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.exists_derivation_over_algebraic_extension.uniformization_error_bound P ha harnack_imaginary_part hE.eventually_norm_sub_fderiv_le_second_variable hle_121.eventually_norm_sub_fderiv_le_second_variable (hE.approximation_disagreement_bound hle_121) hτ (hT P hP)
  calc dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P n a E')
      ≤ dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) + dist (w.exists_derivation_over_algebraic_extension.con_100 P n a E) (w.exists_derivation_over_algebraic_extension.con_100 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * exists_uniform_approximation_exponent (τ + τ') T := add_le_add (hQ E hE) hd

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
