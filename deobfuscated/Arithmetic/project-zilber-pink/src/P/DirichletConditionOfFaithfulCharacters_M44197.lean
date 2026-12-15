import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736
import P.DescendedCharacterRestrict_M86658
import P.AlgebraMapRestrictNormalSmul_M10642
import P.IdealGaloisIffInertiaNeBot_M10454
import P.InertiaTrivialIffRestriction_M09938
import P.MemRealPlacesIff_M49796
import P.ExistsIdealCharacter_M94425

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

theorem dirichlet_condition_of_faithful_characters
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → galois_character_condition K M ψ) :
    dirichlet_series_condition_1 := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, h_loc_2301, hlo_136⟩ :=
    h K (integer_polynomial_pair_condition.derivation_constant_field_3 ψ) (integer_polynomial_pair_condition.descended_galois_character ψ) (integer_polynomial_pair_condition.galois_character_map_injective ψ)
  obtain ⟨c, commute_adjoin_of_commute_pow, h_loc_16502, hc⟩ := integer_polynomial_pair_condition.exists_ideal_character (integer_polynomial_pair_condition.descended_galois_character ψ) hm hlo_136
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (integer_polynomial_pair_condition.derivation_constant_field_3 ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (integer_polynomial_pair_condition.derivation_constant_field_3 ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (integer_polynomial_pair_condition.inertia_trivial_iff_restriction ψ Q).1 hI
      have hnr : ¬ ideal_galois_condition K (integer_polynomial_pair_condition.derivation_constant_field_3 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, integer_polynomial_pair_condition.ideal_galois_iff_inertia_ne_bot]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((h_loc_2301 _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra eva_108
        exact hnle (le_sup_right.trans (hp.eq_of_le eva_108 le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, ideal_character_eq_frobenius _ hp hp0]
      have hfr := integer_polynomial_pair_condition.character_frobenius_eq (K := K) (M := integer_polynomial_pair_condition.derivation_constant_field_3 ψ) (integer_polynomial_pair_condition.descended_galois_character ψ)
        (Q := Q.under (𝓞 (integer_polynomial_pair_condition.derivation_constant_field_3 ψ)))
        (τ := AlgEquiv.restrictNormalHom (integer_polynomial_pair_condition.derivation_constant_field_3 ψ) σ) (by rwa [hpu])
        (integer_polynomial_pair_condition.arith_frobenius_restrict_normal (integer_polynomial_pair_condition.derivation_constant_field_3 ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, integer_polynomial_pair_condition.descended_character_restrict]
    · rw [if_neg hI]
      have hr : ideal_galois_condition K (integer_polynomial_pair_condition.derivation_constant_field_3 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, integer_polynomial_pair_condition.ideal_galois_iff_inertia_ne_bot]
        exact fun hb => hI ((integer_polynomial_pair_condition.inertia_trivial_iff_restriction ψ Q).2 hb)
      have hle := (h_loc_2301 _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [h_loc_16502]
    exact integer_polynomial_pair_condition.mem_real_places_iff_1 ψ v φ τ hφ hτ

end two_operator_vanishing_principle

end Deduction_1
