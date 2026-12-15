module
public import P.FieldValuedPoint_M53298
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

namespace w_arith.V.FieldExtensionData

theorem derivation_jacobian_apply {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : der_108 d u = der_117 d u :=
  (Matrix.det_transpose _).symm

theorem val_eq_hom {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem number_field_of_valuation_compatibility (h : valuation_compatibility_with_absolute_values) : number_field_arithmetic_condition_7 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem commuting_contraction_of_absolute_value (h : jacobian_absolute_value_comparison) : w_arith.V.InjectiveCommutingContraction := by
  classical
  intro X K₀ _ _ h_loc_20226 ι n aev_100 T₀ hT B _ u _ blo_104
  obtain ⟨ψ, S, G, N, hψ, hS, h_loc_22808, H⟩ := h X.K X.κ K₀ h_loc_20226 X.local_field_condition_5 X.fg ι n X.s aev_100 T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (der_108 aev_100 (u a)))), N, hS,
    fun c hc => by simp [h_loc_22808 hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (der_108 aev_100 (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [val_eq_hom z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => val_eq_hom z c ▸ hw c hc) a (derivation_jacobian_apply aev_100 (u a) ▸ blo_104 a)
    have ex : z.val ψ * z.val (ι (der_108 aev_100 (u a))) = z.φ x := by
      rw [val_eq_hom z ⟨ψ, m₁⟩, val_eq_hom z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← derivation_jacobian_apply]; rfl))
    have specialize_coefficients : z.val (der_108 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [derivation_jacobian_apply, ← hy, val_eq_hom]
    exact ⟨e, specialize_coefficients ▸ ne, by rw [ex, specialize_coefficients]; exact le₁, by rw [ex, specialize_coefficients]; exact le₂⟩

end w_arith.V.FieldExtensionData
