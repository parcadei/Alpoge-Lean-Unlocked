module
public import P.IsScalarMatrix_M39924
public import P.GaloisValuationOfLiesOver_M78478
public import P.ExistsRamifiedPrimeOfDvdDiscr_M73005
public import P.LiesOverOfPrimeMem_M19178
public import P.ValuationRestrictPrimeIndex_M02651
public import P.PrimeIdealIndexPos_M93842

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField

theorem height_one_place_condition_2 : inertia_moves_embedding_of_dvd_discr := by
  intro F L _ _ _ _ _ l w local_measure_eq hl hdisc hw
  obtain ⟨P, h_loc_11775, h_loc_2301⟩ := exists_ramified_prime_of_dvd_discr hl hdisc
  obtain ⟨a, h_loc_18871⟩ := finite_place_extension_comparison hl w hw local_measure_eq P h_loc_11775
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have h_loc_11950 : finite_place_order P (π : F) = 1 := by
    simp [finite_place_order, hπ]
  have key := valuation_restrict_prime_index a w P h_loc_18871 (π : F)
  rw [h_loc_11950, mul_one] at key
  have h_loc_21868 := prime_ideal_index_pos w
  have h_loc_9963 : ¬ (prime_ideal_index_1 (F := ℚ) w : ℤ) ∣ finite_place_order w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < prime_ideal_index_1 (F := ℚ) w := by exact_mod_cast h_loc_21868
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (prime_ideal_index_1 (F := ℚ) w : ℤ) * 1 =
          (prime_ideal_index_1 (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : Corollaries_1.prime_lies_over w v := rfl
  obtain ⟨σ, hσ, eva_108⟩ := Corollaries_1.galois_valuation_of_lies_over hwv (a π) h_loc_9963
  exact ⟨σ, a, hσ, fun h => eva_108 (RingHom.congr_fun h π)⟩

end Corollaries_1.SubspaceDegree
