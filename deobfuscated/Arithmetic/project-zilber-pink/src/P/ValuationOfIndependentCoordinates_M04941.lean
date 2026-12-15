import P.MemValuationSubringOfIsIntegral_M63615

set_option autoImplicit false

namespace finite_scale_index.dist_le_of_observable_family_close.T

theorem valuation_of_independent_coordinates {K : Type*} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) : IsDiscreteValuationRing U := by
  have mem : ∀ a : NumberField.RingOfIntegers K, algebraMap _ K a ∈ U := fun a =>
    mem_valuation_subring_of_is_integral_1 (R := ℤ) a.2 U fun n => by simp
  set f : NumberField.RingOfIntegers K →+* U := (algebraMap _ K).codRestrict U.toSubring mem
  have exists_monic_division_degree_bound : ∀ a s, s ∉ (IsLocalRing.maximalIdeal U).comap f → algebraMap _ K a * (algebraMap _ K s)⁻¹ ∈ U := fun a s hs => by
    have : U.valuation (algebraMap _ K s) = 1 := (U.valuation_eq_one_iff (f s)).mp (of_not_not hs)
    exact mul_mem (mem a) ((U.valuation_le_one_iff _).mp (by rw [map_inv₀, this, inv_one]))
  have ne : (IsLocalRing.maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) x
    rw [div_eq_mul_inv]; exact exists_monic_division_degree_bound a s fun m => nonZeroDivisors.ne_zero hs (e.le m)
  let P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) := ⟨_, inferInstance, ne⟩
  rw [← ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K) (by rintro x ⟨a, s, hs, rfl⟩; exact exists_monic_division_degree_bound a s hs) h]
  have : IsLocalization.AtPrime (P.valuationSubringAtPrime K) P.asIdeal :=
    Localization.subalgebra.isLocalization_ofField K P.asIdeal.primeCompl _
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ P.ne_bot _

theorem comap_valuation_lt_one {E F : Type*} [Field E] [Field F] (U : ValuationSubring F) (f : E →+* F) (a : E) :
    (U.comap f).valuation a < 1 ↔ U.valuation (f a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

end finite_scale_index.dist_le_of_observable_family_close.T
