import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem projective_vanishing_ideal : valuation_extension_of_discriminant_error := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.exists_map_of_projective_relations.has_100
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have mixed_anticommutator_eq_scaled_delta : M.par (S.adj_100 β) ∈ M.ring hC β := by
    have := (hM.par (S.adj_100 β)).1
    rwa [M.atlas_invariant_under_adjoint] at this
  have ev : ∀ a ∈ M.Pol_101 β, ∀ a' ∈ M.Pol_101 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [ResidueValuationFamily.ev]
    rw [hM.residue_reduction_add _ _ _ h.2.1 h'.2.1, hM.reduce_prime_pow_mul _ _ _ h.2.1 h'.2.1]
    exact ⟨Place_1.has_value_at_add _ hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hm.value β a h).1 (hm.value β a' h').1,
      Place_1.residue_congr_mul _ hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (Place_1.place_val_eq_zero_iff _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [comparison_condition_at, M.atlas_invariant_under_adjoint, S.pointwise_refl_eq_1]
    constructor <;> rintro ⟨u, hu, v, wed_100, rfl⟩ <;> exact ⟨v, wed_100, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, wed_100, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem wed_100 hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, wed_100, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha wed_100, by ring⟩
  · rintro _ ⟨u, hu, v, wed_100, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem mixed_anticommutator_eq_scaled_delta wed_100
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.adj_100 β)) = 0 := (hm.reduction_val_transport (fun c hc => b.modular_multiplier_eq_one hc) mixed_anticommutator_eq_scaled_delta).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ mixed_anticommutator_eq_scaled_delta _ wed_100).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem mixed_anticommutator_eq_scaled_delta h'
    have : M.v β.1 (M.par (S.adj_100 β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.residue_reduction_add _ _ _ a1.2.1 a2.2.1, hM.reduce_prime_pow_mul _ _ _ x1.2.1 h.2.1, hM.reduce_prime_pow_mul _ _ _ mixed_anticommutator_eq_scaled_delta.2.1 h'.2.1,
      (hM.ad_mul_vec_eq_zero_map _ _ this.le).mpr this, zero_mul, add_zero]

end w_arith.ValuedFieldExtensions_5.Loc
