module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal

public theorem extended_weight_bound : admissibility_core_hypothesis_1 := by
  intro hG hP hN _ g M hM τ he hτ E _ _ x hx z ev hz
  obtain ⟨ne, inj, -⟩ := hP g M hM τ he hτ
  have infinite_place_bounds_1 : ∀ {w} {κ : ℂ} {y}, the_102 M τ w = κ • y → κ ≠ 0 := fun h e => ne _ (by rw [h, e, zero_smul])
  have uniq : ∀ {w} {a b : E →ₐ[base_field] ℂ}, BoundedPowerSeriesSum τ x w a → BoundedPowerSeriesSum τ x w b → a = b := by
    rintro w a b ⟨κ, h⟩ ⟨κ', h'⟩
    obtain rfl : κ = κ' := by simpa [hx.2.1] using congrFun (h.symm.trans h') (standard_derivation_conditions hM)
    have e : ∀ c, a (x c) = b (x c) := fun c => mul_left_cancel₀ (infinite_place_bounds_1 h) (congrFun (h.symm.trans h') c)
    refine AlgHom.ext fun y => ?_
    have hy : y ∈ IntermediateField.adjoin base_field (Set.range x) := hx.1 ▸ IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem _ h => exact h.elim fun c h => h ▸ e c
    | algebraMap c => rw [a.commutes, b.commutes]
    | add _ _ _ _ p q => rw [map_add, map_add, p, q]
    | inv _ _ p => rw [map_inv₀, map_inv₀, p]
    | mul _ _ _ _ p q => rw [map_mul, map_mul, p, q]
  obtain ⟨κ, hκ⟩ := id hz
  have mat_109 : ∀ (σ : ℂ ≃ₐ[base_field] ℂ) w, TranslatedFrame τ M σ z w ↔ BoundedPowerSeriesSum τ x w ((σ : ℂ →ₐ[base_field] ℂ).comp ev) := fun σ w => by
    have e : (fun c => σ (the_102 M τ z c)) = σ κ • fun c => σ (ev (x c)) :=
      funext fun c => by rw [hκ]; exact map_mul σ _ _
    refine ⟨fun ⟨d, hd⟩ => ?_, fun ⟨d, hd⟩ => ⟨σ κ * d⁻¹, ?_⟩⟩
    · have d₀ : d ≠ 0 := fun h => ne z (funext fun c => σ.injective (by simpa [h] using congrFun hd c))
      exact ⟨d⁻¹ * σ κ, by rw [mul_smul, eq_inv_smul_iff₀ d₀, ← hd, e]; rfl⟩
    · rw [e, hd, smul_smul, inv_mul_cancel_right₀ (infinite_place_bounds_1 hd)]
      rfl
  refine ⟨fun _ h => uniq h hz, mat_109, fun w => ?_, fun a => ⟨?_, fun h => ?_⟩⟩
  · rw [← inj z w]
    refine ⟨fun ⟨d, hd⟩ => ⟨κ * d⁻¹, ?_⟩, fun ⟨d, hd⟩ => ⟨d⁻¹ * κ, ?_⟩⟩
    · rw [hκ, hd, smul_smul, inv_mul_cancel_right₀ (infinite_place_bounds_1 hd)]
    · rw [mul_smul, eq_inv_smul_iff₀ (infinite_place_bounds_1 hd), ← hd, hκ]
  · rintro ⟨y, rfl⟩ σ h
    exact DFunLike.congr_fun (uniq ((mat_109 σ z).1 h) hz) y
  · have := (hN g M hM τ he hτ E x hx).1
    refine (hG E ev).1 a fun σ k => h σ ((mat_109 σ z).2 ?_)
    rwa [show (σ : ℂ →ₐ[base_field] ℂ).comp ev = ev from AlgHom.ext k]

end w_arith.AbelianHeights_1.Dual
