import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.DescendedCharacterRestrict_M86658
import P.AlgebraMapRestrictNormalSmul_M10642
import P.InertiaEqBotIffRamificationIdxEqOne_M90195

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem inertia_trivial_iff_restriction (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (derivation_constant_field_3 ψ))).inertia Gal(↥(derivation_constant_field_3 ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (derivation_constant_field_3 ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ derivation_constant_field_3 ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : derivation_constant_field_3 ψ) :=
        (isIntegral_algHom_iff ((derivation_constant_field_3 ψ).val.restrictScalars ℤ)
          (derivation_constant_field_3 ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have exists_det_difference_representation : ψ.ker ≤ (AlgEquiv.restrictNormalHom (derivation_constant_field_3 ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply galois_character_map_injective ψ
      rw [descended_character_restrict, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (derivation_constant_field_3 ψ)),
        algebraMap (𝓞 (derivation_constant_field_3 ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (derivation_constant_field_3 ψ) g • x) =
          g • algebraMap (𝓞 (derivation_constant_field_3 ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (derivation_constant_field_3 ψ) (x : derivation_constant_field_3 ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (derivation_constant_field_3 ψ)) ψ.ker
      (Q.under (𝓞 (derivation_constant_field_3 ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) exists_det_difference_representation hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply galois_character_map_injective ψ
    rw [descended_character_restrict, h g hg, map_one]
  · intro h g hg
    have h1 := restrict_mem_inertia (derivation_constant_field_3 ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← descended_character_restrict, h1, map_one]

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
