import P.RationalAdjointSpan_M74189
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

namespace PolynomialExpansion_9

theorem gaussian_pair_bound {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem algebraic_coordinate_data_mono (intermediate_field_matrix_condition_8 : ValuationBoundMonotonicity) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : AlgebraicCoordinateData r x m n N) :
    AlgebraicCoordinateData r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (intermediate_field_matrix_condition_8.mono h)⟩

theorem period_embedding_of_odd_coordinates (iterated_bound_of_le : PowerClassTransfer) (finite_size_condition_1 : absolute_value_restriction_condition_3) (matrix_algebra_property : polynomial_identity_condition) {E : List Sea_100} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), IntermediateFieldIndependence_2.TrivialPolynomialReduction L τ → ∀ x, Proj E r x → IndexedFunctionCompatibility r x →
      period_embedding_of_projective_criterion L τ (fun i : Fin r => x (2 * i + 1)) ≤ period_embedding_of_projective_criterion L τ fun i : Fin r => x (2 * i)) : ¬search_family_condition_1 E r n N := by
  rintro ⟨γ, p, -, ⟨t0, exc_101⟩, szp_100⟩
  obtain ⟨τ, -, hτ⟩ := iterated_bound_of_le.avoid ℕ γ ∅ Set.countable_empty
  have eva_108 : p.val (bound_of_adjoint_spectral_condition τ γ) ≠ 0 := fun h0 => hτ ((iterated_bound_of_le.relation γ τ).2 ⟨p, h0, t0, exc_101⟩)
  obtain ⟨x, hpx, h_le_2154, hnx⟩ := szp_100 τ eva_108
  obtain ⟨L, hB, hγ⟩ := matrix_algebra_property γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have h_loc_18170 : coefficient_sequence_condition r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx h_le_2154) (not_le.2 (finite_size_condition_1 L ℂ τ hB r n N x _ h_le_2154 h_loc_18170))

end PolynomialExpansion_9

open PolynomialExpansion_9 in
theorem mv_polynomial_abs_intermediate_field : absolute_value_compatibility_5 := by
  intro T iterated_bound_of_le SL C matrix_transform_bound intermediate_field_matrix_condition_8 finite_size_condition_1 matrix_algebra_property ZeroSeparation Ei
  let S : (List Sea_100 × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬IndexedFunctionCompatibility q.1.2.1 x ∨
    AlgebraicCoordinateData q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      search_family_condition_1 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List Sea_100 × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List Sea_100 × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List Sea_100 × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have exists_factorial_unit_bound : Primrec fun q : (List Sea_100 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have residue_comparison_coordinate_transform : Primrec fun q : (List Sea_100 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have wed_100 : Computable fun p : ((List Sea_100 × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : uniform_padic_predicate fun (q : (List Sea_100 × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.computation_data.comp ZeroSeparation.proj (v := fun p : ((List Sea_100 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List Sea_100 × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp wed_100
  have h2 : uniform_padic_predicate fun (q : (List Sea_100 × ℕ × ℕ) × ℕ) x => IndexedFunctionCompatibility q.1.2.1 x :=
    T.computation_data.comp ZeroSeparation.reindex_coefficients (v := fun p : ((List Sea_100 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List Sea_100 × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp wed_100
  have h3 : uniform_padic_predicate fun (q : (List Sea_100 × ℕ × ℕ) × ℕ) x =>
      AlgebraicCoordinateData q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.computation_data.comp ZeroSeparation.pos (v := fun p : ((List Sea_100 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List Sea_100 × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair exists_factorial_unit_bound residue_comparison_coordinate_transform))).to_comp wed_100
  have h4 : uniform_padic_predicate fun (q : (List Sea_100 × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      search_family_condition_1 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.computation_data.comp ZeroSeparation.primitive_recursive_bound_4 (v := fun p : ((List Sea_100 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List Sea_100 × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair exists_factorial_unit_bound residue_comparison_coordinate_transform))).to_comp wed_100
  have hS : uniform_padic_predicate S :=
    T.computation_data.or (C _ _ h1) (T.computation_data.or (C _ _ h2) (T.computation_data.or h3 h4))
  have h_le_3987 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : IndexedFunctionCompatibility a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨is_compatible_lie_extension, lie_103, h_arg_13241⟩ := matrix_transform_bound (List Sea_100 × ℕ × ℕ) S hS h_le_3987
  let exists_symplectic_action_with_shift : ℕ → ℕ := fun k => ((decode₂ (List Sea_100 × ℕ × ℕ) k).map is_compatible_lie_extension).getD 0
  have hN1 : Computable exists_symplectic_action_with_shift :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (lie_103.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), exists_symplectic_action_with_shift i
  have hW : Computable W := (computable_partial_sum_1 hN1).comp hG
  have hbound : ∀ (E : List Sea_100) (r m : ℕ), is_compatible_lie_extension (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact gaussian_pair_bound (by omega) (gaussian_pair_bound (by omega) (by omega))
    have h1 : exists_symplectic_action_with_shift (encode (E, r, m)) = is_compatible_lie_extension (E, r, m) := by
      show ((decode₂ (List Sea_100 × ℕ × ℕ) (encode (E, r, m))).map is_compatible_lie_extension).getD 0 = is_compatible_lie_extension (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := exists_symplectic_action_with_shift) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, SublatticeShiftAndTailConditions.bounded_sum_of_computable hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := h_arg_13241 (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, algebraic_coordinate_data_mono intermediate_field_matrix_condition_8 ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (period_embedding_of_odd_coordinates iterated_bound_of_le finite_size_condition_1 matrix_algebra_property H)

end w_arith.EffectiveForm_1
