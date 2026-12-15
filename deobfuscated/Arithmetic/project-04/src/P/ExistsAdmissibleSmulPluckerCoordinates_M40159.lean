module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

theorem exists_admissible_smul_plucker_coordinates (hR : number_field_valuation_approximation) (hD : adapted_derivation_basis) (hE : number_field_extension_condition_11) {k : Type}
    [Field k] [NumberField k] {V : ProperIntegralVariety k} (K : V.CartierDivisor) (hK : K.ExponentialIntegrabilityBounds) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.is_admissible_volume_form (φ • plucker_coordinates τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, aev_100, has_deriv_at_radial_eval⟩ := hD k V τ hτ
  obtain ⟨E, h_loc_24243, h_loc_24041⟩ := hE k V.K V.dim (hR k V) aev_100
  have h1 : E (plucker_coordinates τ) = 1 := by
    have hm : (Matrix.of fun i j => aev_100 j (τ i)) = 1 := by
      ext i j
      simp [has_deriv_at_radial_eval, Matrix.one_apply]
    rw [plucker_coordinates, h_loc_24243, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have h_loc_10146 : ω = E ω • plucker_coordinates τ := by
    apply h_loc_24041
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← h_loc_10146]

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
