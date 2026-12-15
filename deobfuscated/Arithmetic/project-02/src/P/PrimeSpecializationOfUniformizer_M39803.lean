import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace abs_100

theorem integer_mem_valuation_subring {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (x : 𝓞 F) :
    (x : F) ∈ O := by
  have h : IsIntegral O (x : F) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

def toPol_101 {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) : 𝓞 F →+* O where
  toFun x := ⟨x, integer_mem_valuation_subring O x⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem inv_mem_of_residue_ne_zero {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (s : 𝓞 F)
    (hs : toPol_101 O s ∉ IsLocalRing.maximalIdeal O) : (s : F)⁻¹ ∈ O := by
  have hu : IsUnit (toPol_101 O s) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨u, hu⟩ := hu
  have h1 : (s : F) * (((u⁻¹ : Oˣ) : O) : F) = 1 := by
    have h2 := congrArg (fun z : O => (z : F)) u.mul_inv
    simp only [hu] at h2
    simpa [toPol_101] using h2
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Oˣ) : O).2

open IsDedekindDomain in
theorem prime_specialization_of_uniformizer (F : Type) [Field F] [NumberField F] (O : ValuationSubring F) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have hpb : (IsLocalRing.maximalIdeal O).comap (toPol_101 O) ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have hb' : toPol_101 O b ∉ IsLocalRing.maximalIdeal O := by
      intro h
      have hmem : b ∈ (IsLocalRing.maximalIdeal O).comap (toPol_101 O) := h
      rw [hbot, Ideal.mem_bot] at hmem
      exact nonZeroDivisors.ne_zero hb hmem
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (integer_mem_valuation_subring O a) (inv_mem_of_residue_ne_zero O b hb')
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨(IsLocalRing.maximalIdeal O).comap (toPol_101 O), inferInstance, hpb⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime F v ≤ O := by
    rintro x ⟨a, s, hs, rfl⟩
    exact O.mul_mem _ _ (integer_mem_valuation_subring O a) (inv_mem_of_residue_ne_zero O s hs)
  have h_loc_5482 := ValuationSubring.eq_of_le_of_ne_top _ hle hO
  have key : IsDiscreteValuationRing (HeightOneSpectrum.valuationSubringAtPrime F v) ∧
      Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)) := by
    have := v.isMaximal
    have : IsLocalization.AtPrime (HeightOneSpectrum.valuationSubringAtPrime F v) v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField F v.asIdeal.primeCompl _
    refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _, ?_⟩
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv
  rw [← h_loc_5482]
  exact key

end abs_100

theorem abs_100 : closed_absolute_value_bound := by
  intro F _ _ O hO
  exact abs_100.prime_specialization_of_uniformizer F O hO

end w_arith.ValuedFieldExtensions_5.Scheme
