import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.NumberFieldTowerEstimate_M03399

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem exists_galois_extension_of_bounds {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q₁ Q₂ : ℕ} (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra K M)
      (_ : IsScalarTower K L M) (_ : IsGalois K M) (ζ₁ ζ₂ : 𝓞 M), IsPrimitiveRoot ζ₁ Q₁ ∧
      IsPrimitiveRoot ζ₂ Q₂ ∧
      (∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
        g • ζ₂ = ζ₂ → g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q₁ : 𝓞 K) ∉ p → (Q₂ : 𝓞 K) ∉ p → ¬ ideal_galois_condition K L p →
        ¬ ideal_galois_condition K M p := by
  classical
  obtain ⟨L₁, _, _, _, _, _, hG₁, ζ, hζ, h_arg_7710, h_arg_8473⟩ :=
    number_field_tower_estimate (K := K) (L := L) hQ₁
  obtain ⟨M, _, _, _, _, _, hG₂, ζ₂, hζ₂, h_arg_5236, h_arg_41⟩ :=
    number_field_tower_estimate (K := K) (L := L₁) hQ₂
  have : NeZero Q₁ := ⟨hQ₁.ne_zero⟩
  let h_loc_17580 : Algebra L M := ((algebraMap L₁ M).comp (algebraMap L L₁)).toAlgebra
  have h_loc_23854 : ∀ x : L, algebraMap L M x = algebraMap L₁ M (algebraMap L L₁ x) := fun _ => rfl
  have h_loc_8193 : IsScalarTower K L M := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [h_loc_23854, ← IsScalarTower.algebraMap_apply K L L₁, ← IsScalarTower.algebraMap_apply K L₁ M]
  let f : 𝓞 L₁ →+* M := (algebraMap L₁ M).comp (algebraMap (𝓞 L₁) L₁)
  have hf : Function.Injective f :=
    (algebraMap L₁ M).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L₁) L₁)
  have hμ : IsPrimitiveRoot (f ζ) Q₁ := hζ.map_of_injective hf
  refine ⟨M, inferInstance, inferInstance, h_loc_17580, inferInstance, h_loc_8193, hG₂, hμ.toInteger, ζ₂,
    hμ.toInteger_isPrimitiveRoot, hζ₂, ?_, ?_⟩
  · intro g h_mem_2490 hg₁ hg₂
    have h₁ : g (f ζ) = f ζ := congrArg Subtype.val hg₁
    have hres : g.restrictNormal L₁ = 1 := by
      apply h_arg_7710
      · intro x
        apply (algebraMap L₁ M).injective
        rw [AlgEquiv.restrictNormal_commutes, ← h_loc_23854, h_mem_2490, h_loc_23854]
      · apply Subtype.ext
        apply (algebraMap L₁ M).injective
        change algebraMap L₁ M (g.restrictNormal L₁ (ζ : L₁)) = algebraMap L₁ M (ζ : L₁)
        rw [AlgEquiv.restrictNormal_commutes]
        exact h₁
    apply h_arg_5236 g _ hg₂
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, hres]
    rfl
  · intro p hp h₁ h₂ hL
    exact h_arg_41 p hp h₂ (h_arg_8473 p hp h₁ hL)

end

end two_operator_vanishing_principle

end Deduction_1
