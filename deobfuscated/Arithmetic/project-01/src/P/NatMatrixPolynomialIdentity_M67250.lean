module
public import P.MultivariatePolynomialCondition_M84517

@[expose] public section

namespace w_arith.AbelianHeights_1

open Matrix

theorem nat_matrix_polynomial_identity : symplectic_witness_of_theta_inverse := by
  intro hB hE h_le_8207 hInj blo_104 g
  obtain ⟨K, hK, hle_121⟩ := hE g
  refine ⟨K, hK, fun M hM height_ratio_le τ τ' hτ hτ' h_loc_758 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ height_ratio_le
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ height_ratio_le
  have h_loc_13670 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_loc_758
  obtain ⟨R, b, hF'⟩ := h_le_8207 g τ τ' hτ hτ' (hle_121 M hM hKM τ τ' hτ hτ' h_loc_13670)
  have outside_exceptional_primes : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaled_period_vector τ M p q + b =
      scaled_period_vector τ' M p q + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaled_period_vector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_loc_13670 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact blo_104 g M τ τ' R b hM h2 hτ hτ' hF' outside_exceptional_primes

end w_arith.AbelianHeights_1
