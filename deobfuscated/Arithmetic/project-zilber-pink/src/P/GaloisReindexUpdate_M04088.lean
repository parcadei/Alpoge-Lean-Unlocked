module
public import P.NumberFieldCoordinateConditions_M21008

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open scoped NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.GaloisExtensions_2

open com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open scoped Classical in
theorem galois_reindex_update {κ ν : Type} (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ) (x y : ν)
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) :
    FlatUltrafilterModel.galois_reindex_weights (Function.update pos α₀ y) σ translation_domain_condition = FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hyx : y ≠ x := fun h => hy ⟨α₀, hx.trans h.symm⟩
  have h_loc_12675 : ∀ β, Function.update pos α₀ y β = if β = α₀ then y else pos β := fun β => by
    rw [Function.update_apply]
  have hinj : Function.Injective (Function.update pos α₀ y) := by
    intro a b hab
    rw [h_loc_12675, h_loc_12675] at hab
    by_cases ha : a = α₀ <;> by_cases hb : b = α₀
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hy
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hy
    · rw [if_neg ha, if_neg hb] at hab
      exact hpos hab
  funext ⟨γ, τ'⟩
  rw [Function.comp_apply]
  by_cases hτ : τ' = σ
  · rw [hτ]
    by_cases hγx : γ = x
    · rw [hγx, Equiv.swap_apply_left]
      simp only [FlatUltrafilterModel.galois_reindex_weights, if_true]
      rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨a, ha⟩
        exact hy ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        rw [h_loc_12675] at ha
        by_cases h : a = α₀
        · rw [if_pos h] at ha
          exact hyx ha
        · rw [if_neg h] at ha
          exact h (hpos (ha.trans hx.symm))
    by_cases h_loc_14829 : γ = y
    · rw [h_loc_14829, Equiv.swap_apply_right]
      simp only [FlatUltrafilterModel.galois_reindex_weights, if_true]
      have h1 : Function.update pos α₀ y α₀ = y := by rw [h_loc_12675, if_pos rfl]
      rw [← hx, hpos.extend_apply]
      have h2 := hinj.extend_apply translation_domain_condition 0 α₀
      rwa [h1] at h2
    have eva_108 : (γ, σ) ≠ (x, σ) := fun h => hγx (congrArg Prod.fst h)
    have hne' : (γ, σ) ≠ (y, σ) := fun h => h_loc_14829 (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne eva_108 hne']
    simp only [FlatUltrafilterModel.galois_reindex_weights, if_true]
    by_cases hr : ∃ β, pos β = γ
    · obtain ⟨β, rfl⟩ := hr
      have hβ : β ≠ α₀ := fun h => hγx (by rw [h, hx])
      have hβ' : Function.update pos α₀ y β = pos β := by rw [h_loc_12675, if_neg hβ]
      rw [hpos.extend_apply]
      have h2 := hinj.extend_apply translation_domain_condition 0 β
      rwa [hβ'] at h2
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ ?_]
      rintro ⟨a, ha⟩
      rw [h_loc_12675] at ha
      by_cases h : a = α₀
      · rw [if_pos h] at ha
        exact h_loc_14829 ha.symm
      · rw [if_neg h] at ha
        exact hr ⟨a, ha⟩
  · have eva_108 : (γ, τ') ≠ (x, σ) := fun h => hτ (congrArg Prod.snd h)
    have hne' : (γ, τ') ≠ (y, σ) := fun h => hτ (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne eva_108 hne']
    simp only [FlatUltrafilterModel.galois_reindex_weights, if_neg hτ]

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.GaloisExtensions_2
