module
public import P.TorsionCongruenceTransport_M91382
public import P.EqScalarAddSmulIffEntries_M05836

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem uniformization_endomorphism_relation (hF : sharp_szpiro_conjecture_3) (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) (he₁ : torsion_basis_condition W₁ p e₁)
    (he₂ : torsion_basis_condition W₂ p e₂) {ω : ℂ} (h_loc_1216 : ω ∈ root_relation_subgroup L₁ L₁)
    {h_arg_3200 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_arg_14026 : ∀ z, h_arg_3200 (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, torsion_map_matrix e₁ e₁ h_arg_3200 ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ root_relation_subgroup L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (h_loc_21656 : ∀ z, Ψ₁ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, torsion_map_matrix e₁ e₂ Ψ₁ ≠ a • 1 + b • torsion_map_matrix e₁ e₁ h_arg_3200)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (h_loc_23833 : τ ω = ω) (h_arg_1925 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have h_loc_21969 : ∀ z, h_arg_3200 (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₁ L₁ (τ ω * z) := by
    simpa only [h_loc_23833] using h_arg_14026
  have h_loc_7366 : ∀ z, Ψ₁ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (τ β₁ * z) := by
    simpa only [h_arg_1925] using h_loc_21656
  have h_mem_710 := torsion_congruence_transport hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) h_loc_1216 h_arg_14026 h_loc_21969
  have h_le_3251 := torsion_congruence_transport hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ h_loc_21656 h_loc_7366
  obtain ⟨c, hc⟩ := scalar_of_commuting_outside_span hN h_mem_710.symm h_le_3251.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← torsion_map_matrix_apply he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end Corollaries_1
