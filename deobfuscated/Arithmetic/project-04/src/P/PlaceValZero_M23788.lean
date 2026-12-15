import P.PointTransferHypotheses_M36082
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open w_arith.V PowerSeries

namespace w_arith.dyadic_derivation_condition.IntegralCoordinates_4

variable {K E : Type} [Field K] [Field E]

private def laurent_point_subring (z : FieldValuedPoint K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def valuation_ring_eval (z : FieldValuedPoint K E) : laurent_point_subring z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def laurent_series_point_1 (z : FieldValuedPoint K E) : FieldValuedPoint (LaurentSeries K) E :=
  ⟨laurent_point_subring z, valuation_ring_eval z⟩

private theorem power_series_valuation_eq_constant_term (z : FieldValuedPoint K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (laurent_series_point_1 z).A ∧
      (laurent_series_point_1 z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (laurent_series_point_1 z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [FieldValuedPoint.val, hmem, hp, ↓reduceDIte]
  change valuation_ring_eval z ⟨_, hmem⟩ = _
  simp only [valuation_ring_eval, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem place_val_zero (z : FieldValuedPoint K E) : z.val 0 = 0 := by
  simp only [FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem laurent_inv_eq_power_series_inv (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem laurent_valuation_dichotomy (z : FieldValuedPoint K E) (hz : LocallyScaledValuation z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (laurent_series_point_1 z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (laurent_series_point_1 z).A ∧
        (laurent_series_point_1 z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (power_series_valuation_eq_constant_term z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [laurent_inv_eq_power_series_inv p hc]
  refine ⟨(power_series_valuation_eq_constant_term z _ hinv).1, ?_⟩
  rw [(power_series_valuation_eq_constant_term z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem exists_laurent_series_specialization (z : FieldValuedPoint K E) (hz : LocallyScaledValuation z) :
    ∃ z' : FieldValuedPoint (LaurentSeries K) E, LocallyScaledValuation z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨laurent_series_point_1 z, fun x => ?_, fun p hp => power_series_valuation_eq_constant_term z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact laurent_valuation_dichotomy z hz p
  by_cases tan_101 : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [tan_101]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(power_series_valuation_eq_constant_term z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (power_series_valuation_eq_constant_term z q hmem).2, tan_101, place_val_zero]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact laurent_inv_eq_power_series_inv q tan_101
    rw [hx]
    exact laurent_valuation_dichotomy z hz _

end w_arith.dyadic_derivation_condition.IntegralCoordinates_4
