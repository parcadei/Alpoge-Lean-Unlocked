module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma IsModelOf_1.is_model_of_related (hW : IsModelOf_1 W E) (h : padic_curve_relation W W') :
    IsModelOf_1 W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma padic_curve_relation.discriminant_eq (h : padic_curve_relation W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma IsModelOf_1.discriminant_ne_zero_of_model (hW : IsModelOf_1 W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma IsModelOf_1.exists_weight_filtration_lift (hW : IsModelOf_1 W E) (h : HasCoefficientOrders_1 W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], IsModelOf_1 W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma exists_model_with_reduction_type (h_loc_19368 : curve_local_prime_condition) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → IsModelOf_1 W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), IsModelOf_1 W' E ∧ has_reduction_type W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | h_loc_11950⟩ := h_loc_19368 p W (hW.discriminant_ne_zero_of_model hE)
  · exact ⟨W', κ, hW.is_model_of_related hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.is_model_of_related hT).exists_weight_filtration_lift h_loc_11950
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.discriminant_ne_zero_of_model hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.discriminant_eq, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem local_weierstrass_classification : weierstrass_prime_bound_7 := by
  intro h_loc_19368 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact exists_model_with_reduction_type h_loc_19368 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end Corollaries_1.ConductorCount_1
