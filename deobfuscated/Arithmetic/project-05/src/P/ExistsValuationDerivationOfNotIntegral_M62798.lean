module
public import P.ExistsIntegralPolynomialPresentation_M77832
public import P.PrimePolynomialValuationCondition_M39498
public import P.ExistsLocalDerivationRepresentation_M46373
public import P.ExistsMaximalValueLtOne_M13382

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

theorem exists_valuation_derivation_of_not_integral {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, h_le_85, hR, hB, hBe, h_loc_21411, hunit, hAB⟩ :=
    exists_integral_polynomial_presentation A hA hK h
  have h_loc_13832 : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, h_le_4383, hdi_100⟩ :=
    prime_polynomial_valuation_condition _ T hT q hq v R B e hR h_loc_13832 hBe h_loc_21411
  obtain ⟨h1, h2⟩ :=
    derivation_bound_of_unit_representation v R B h_loc_13832 h_loc_21411 (fun b hb => (hB b).mp hb) hunit d hdR h_le_4383
      h_le_85 hdi_100
  obtain ⟨δ, h_loc_22406, h_loc_5722⟩ := exists_log_derivative_bound v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (h_loc_21411 a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (h_loc_22406 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (h_loc_5722 s hs0 hvs')

end Corollaries_1.GeneratedCotangent_1
