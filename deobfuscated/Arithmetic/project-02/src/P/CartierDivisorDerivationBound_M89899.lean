module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

theorem cartier_divisor_derivation_bound (hFE : number_field_extension_condition_11) (h_loc_5254 : number_field_valuation_approximation) (hCF : local_valuation_condition_3)
    (𝒜 : V.PolynomialReconstructionConditions q s) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.CartierDivisor} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ)) (hκ : K.regular_on_affine (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : rationals_and_tuple_mem_valuation_subring O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * exists_section_derivative_matrix (⇑aev_100) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have h_loc_8506 : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have h_le_170 : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, h_mem_1318, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • plucker_coordinates 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.exists_derivation_test_family i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (h_loc_5254 k V) aev_100
  have h_loc_23993 : ∀ z : Fin V.dim → V.K, E (plucker_coordinates z) = exists_section_derivative_matrix (⇑aev_100) z := fun z => hE z
  have hτ : E (plucker_coordinates 𝒜.τ) = 1 := by
    rw [h_loc_23993]
    unfold exists_section_derivative_matrix
    have : (Matrix.of fun a b => aev_100 b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [has_deriv_at_radial_eval, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * exists_section_derivative_matrix (⇑aev_100) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, h_loc_23993] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [h_loc_8506, h_le_170] at key
  refine ⟨I, ?_⟩
  have com_102 : κ / φ * exists_section_derivative_matrix (⇑aev_100) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : exists_section_derivative_matrix (⇑aev_100) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [com_102]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_mem_1318
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
