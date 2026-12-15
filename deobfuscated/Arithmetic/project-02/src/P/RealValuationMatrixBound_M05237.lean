import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem real_valuation_matrix_bound : matrix_valuation_condition := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.exists_map_of_projective_relations.has_100
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have block_diagonal_adjoint := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(block_diagonal_adjoint 15).2.2.1 (valuation_witness_mono ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine mem_valuation_witness (((block_diagonal_adjoint 15).1 _).mpr fun β => ?_)
    have m := ((block_diagonal_adjoint 7).1 a).mp ha β
    have m' := ((block_diagonal_adjoint 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := id β
    refine property_of_mem_valuation_locus (fun φ => comparison_condition_at M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ derivation_coordinate_eq_sum _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((block_diagonal_adjoint 7).1 a).mp ha β
      have m' := ((block_diagonal_adjoint 7).1 a').mp ha' β
      exact e .. ▸ derivation_coordinate_eq_sum _ _ (deriv_eq_sub_base_value _ m _ ((de β _ m').2 hβ)) (deriv_eq_sub_base_value _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact deriv_eq_sub_base_value _ (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β hc) _ h
  have m := ((block_diagonal_adjoint 7).1 a).mp ha β
  have m' := ((block_diagonal_adjoint 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.finrank_le_sum_local_contributions (if β ∈ S.filtration_data_of_injective_cast then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (Place_1.place_val_eq_zero_iff _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [local_sections_eq_near_of_eq]
  rw [e, hM.residue_reduction_add _ _ _ (hM.valuation_mul_le_one_1 m.2.1 (de β _ m').1.2.1) (hM.valuation_mul_le_one_1 n'.2.1 (de β _ m).1.2.1),
    hM.reduce_prime_pow_mul _ _ _ m.2.1 (de β _ m').1.2.1, hM.reduce_prime_pow_mul _ _ _ n'.2.1 (de β _ m).1.2.1, hM.reduction_neg m'.2.1]
  refine ⟨fun shifted_commutator_sandwich_eq_zero mul_106 => ?_, fun hn k => hC.to_add_valuation_1 _ _ _ _ _ _ (by simpa using β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 g1 (r2 hn k))
    (by simpa using β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 mul_106
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => shifted_commutator_sandwich_eq_zero ((Place_1.place_val_eq_zero_iff _ hC g1).mpr (.inl h))
  have def_101 := hC.intermediate_field_polynomial_condition_holds_6 _ _ β.2 _ _ a0 s0
  rw [(Place_1.value_ne_zero_iff_order_eq_zero _ hC a0 g1).mp shifted_commutator_sandwich_eq_zero, s1, zero_add] at def_101
  rcases β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (.inr mul_106.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, def_101⟩
  · refine ⟨fun h' => ?_, (β.2.order_add_of_order_lt_1 hC (mul_ne_zero a0 s0) (by omega)).trans def_101⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.valuation_neg hC.intermediate_field_polynomial_condition_holds_6] at def_101
    omega

end w_arith.ValuedFieldExtensions_5.Loc
