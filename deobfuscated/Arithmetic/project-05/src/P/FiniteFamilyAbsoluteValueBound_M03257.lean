import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open NumberField V V.ValuationIntegralityCriterion

theorem finite_family_absolute_value_bound_1 : number_field_absolute_value_bound_35 := by
  intro hL S Λ lead hl F _ _ x v h hN hΛ w
  classical
  have h_le_1469 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨block_diagonal_adjoint, I, -, -, hle, hxb, hsup, hfr⟩ :=
    hL S Λ lead hl F x v h hN hΛ w.1 _ h_le_1469 (AbsoluteValueBounds.absolute_value_sum_le_card_bound S w.1)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if x (I t) / x (block_diagonal_adjoint (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have h_le_1258 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if x (I t) / x (block_diagonal_adjoint (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hc0 : ∀ t : S.IndependentTriple lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  have hu : ∀ t, S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t ≠ 0 := by
    intro t
    simp only [System.triple_frame_value, h_le_1258]
    split_ifs with h_arg_2710 h0
    · rw [add_zero]
      exact div_ne_zero (hΛ _ h_arg_2710) (hxb t)
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t : S.IndependentTriple lead,
      (if I t.1 ∈ Λ then 1 else w.1 (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) ≤ 3 := by
    intro t
    split_ifs with h_arg_2710
    · norm_num
    simp only [System.triple_frame_value, h_le_1258, h_arg_2710, ↓reduceIte]
    have hr : w.1 (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨h_loc_16021, hbound⟩ := hfr c hc0 hu
  refine ⟨(block_diagonal_adjoint, I, c), ⟨h_loc_16021, hu⟩, fun I' J' hI' hJ' => ?_⟩
  have height_bound_prod : ∏ t : S.IndependentTriple lead, (if I t.1 ∈ Λ then 1 else w.1 (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) ≤
      3 ^ Fintype.card S.σ := by
    calc ∏ t : S.IndependentTriple lead, (if I t.1 ∈ Λ then 1 else w.1 (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t))
          ≤ ∏ _t : S.IndependentTriple lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => by split_ifs <;> simp) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.IndependentTriple lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (block_diagonal_adjoint (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have h_loc_8506 : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (jacobian_minor Λ x v I' J') = w.1 (jacobian_minor Λ x v I' J') := rfl
    _ ≤ _ := hbound I' J' hI' hJ'
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (block_diagonal_adjoint (S.β (.inl s))))) * 3 ^ Fintype.card S.σ *
          w.1 (S.evaluate_indexed_coordinates lead x v (block_diagonal_adjoint, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

end w_arith.witt_homogeneous_certificate.derivation_place_condition
