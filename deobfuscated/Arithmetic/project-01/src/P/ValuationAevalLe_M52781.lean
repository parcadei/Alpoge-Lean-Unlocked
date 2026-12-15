import P.LevelLeOfParameterSubset_M57282
import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses.integral_polynomial_hypothesis

open NumberField int_106 IsDedekindDomain WithZero
variable {K : Equ_100} [NumberField K] {w : Pad_200 K}

theorem padic_prime_unique (E : TaggedMatrixPreservation w) : Int_102.pol_102 (E.e.comp (algebraMap K Alg_100)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_aeval_le (E : TaggedMatrixPreservation w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := Int_102.valuation_le_one_iff_norm_le_one_1 (E.e.comp (algebraMap K Alg_100)) (z := a)
  rwa [padic_prime_unique] at this

theorem valuation_rat_lt_one (E : TaggedMatrixPreservation w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := valuation_aeval_le E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end PairedCoreHypotheses.integral_polynomial_hypothesis
