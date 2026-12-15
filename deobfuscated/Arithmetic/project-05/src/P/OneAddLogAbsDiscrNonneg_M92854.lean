module
public import P.GrowthDualityHypotheses_M48503
public import P.ApproximateTranslationWeightBound_M52624
public import P.CoeffHeight_M88948

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.is_intermediate_number_field
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem exists_finite_prime_norm_bound (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_ne_208 : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.filtered_finite_place_log_norm_sum z ∧
      ∀ u ∉ V, finite_place_coordinate_condition_1 ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := growth_duality_local_valuation_bound.approximate_translation_weight_bound ω z ho h_ne_208 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem coordinate_height_nonneg (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.filtered_finite_place_log_norm_sum z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end Corollaries_1.LogCotangent_1.is_intermediate_number_field
