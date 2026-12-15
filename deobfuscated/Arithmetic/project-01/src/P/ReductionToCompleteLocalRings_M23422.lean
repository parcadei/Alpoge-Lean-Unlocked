import P.WeightedIrreducibilityBounds_M10298
import P.EtaleSolutionProductRatio_M35017
import P.ComputableTowerConstant_M48566
import P.PrimeIdealCountLtPower_M45138
set_option autoImplicit false

open CanonicalHeights_1.P.is_determinant_ideal in
theorem CanonicalHeights_1.P.reduction_to_complete_local_rings : CanonicalHeights_1.number_field_prime_condition_58 := by
  intro k Ω _ h0
  refine prime_specialization_of_uniformizer (I := fun p s => ∃ v, CanonicalHeights_1.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => residue_matrix_condition_6.F.PrimePowerArithmetic.discriminant_multiplicity_le) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := box_parametrization_bot
  have := Fact.mk hp
  by_contra n
  refine IdealMatrices.not_dvd_discr_of_trivial_inertia (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := height_data_reindex hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
