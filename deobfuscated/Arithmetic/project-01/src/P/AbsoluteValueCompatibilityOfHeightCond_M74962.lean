import P.GaloisEquivariantPlaneData_M89221
import P.FinrankAdjoinLeCardOfGaloisLabels_M81547
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem absolute_value_compatibility_of_height_condition : height_condition_2 → absolute_value_valuation_compatibility_1 := by
  intro lift k Ω _ _ _ _ _ _ _ T hT
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k (RatFunc (algebraicClosure k Ω))).injective
  obtain ⟨T', f, h⟩ := analytic_local_constraints.derivation_of_leibniz_1 (algebraicClosure k Ω) (fun h_loc_21430 σ₀ i => by
    have : IsAlgClosure (RatFunc (algebraicClosure k Ω)) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨O, σ, h⟩ := lift ℚ (RatFunc (algebraicClosure k Ω)) Ω h_loc_21430 (.ofRingEquiv (f := σ₀) fun q => RingHom.map_rat_algebraMap σ₀.toRingHom q) i
    exact ⟨O, σ.toRingEquiv, h⟩) hT
  refine ⟨T', f, fun c => ⟨fun u O' m τ i => ?_, analytic_local_constraints.finrank_adjoin_le_card_of_galois_labels c⟩⟩
  obtain ⟨O, σ, a, b, e⟩ := h O' τ m i
  exact Subtype.ext ((e c).symm.trans (u O a σ b))
end SmoothHypersurfaces_1
