module
public import P.JInvariantOfScaledLattice_M04205
public import P.ModularValueIntegralOfLatticeEndomorph_M38860
public import P.PrimeComplexSubring_M07643

@[expose] public section

namespace Corollaries_1

theorem curve_condition_of_nonintegral_j {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (jInv_1 W)) : weierstrass_curve_condition_1 W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, h_loc_3002⟩ := exists_scaled_lattice L
  have hα' : ∀ ω ∈ (period_pair_of_scale τ μ hμ).lattice, α * ω ∈ (period_pair_of_scale τ μ hμ).lattice := by
    rw [← h_loc_3002]
    exact hα
  have hint : IsIntegral ℤ (modular_discriminant τ) :=
    modular_value_integral_of_lattice_endomorphism hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (jInv_1 W) = modular_discriminant τ := by
    rw [← j_invariant_of_scaled_lattice hL hμ h_loc_3002, jInv_1, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end Corollaries_1
