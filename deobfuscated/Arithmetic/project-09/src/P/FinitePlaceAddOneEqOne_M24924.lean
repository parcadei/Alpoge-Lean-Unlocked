import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion Finset

private theorem finite_place_add_one_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem multivariate_absolute_value_bound : number_field_absolute_value_condition_75 := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨block_diagonal_adjoint, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact AbsoluteValueBounds.finite_place_sum_le w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_le_1258 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (block_diagonal_adjoint (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.IndependentTriple lead, I t.1 ∉ Λ → w (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t) = 1 := by
    intro t ht
    simp only [System.triple_frame_value, h_le_1258, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact finite_place_add_one_eq_one w (lt_of_le_of_ne (hr t.1) h1)
  have combine_arithmetic_bounds : ∀ t : S.IndependentTriple lead, I t.1 ∈ Λ →
      S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t = x (I t.1) / x (block_diagonal_adjoint (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.triple_frame_value, h_le_1258, if_pos ht]
    simp
  have hu : ∀ t, S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [combine_arithmetic_bounds t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.IndependentTriple lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨h_loc_16021, hbound⟩ := hfr c hc0 hu
  refine ⟨(block_diagonal_adjoint, I, c), ⟨h_loc_16021, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases h_arg_2710 : I t.1 ∈ Λ
    · refine ⟨I t.1, h_arg_2710, block_diagonal_adjoint (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [combine_arithmetic_bounds t h_arg_2710] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t h_arg_2710) ht
  · have hU : (∏ t : S.IndependentTriple lead, if I t.1 ∈ Λ then 1 else w.1 (S.triple_frame_value lead x (block_diagonal_adjoint, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (jacobian_minor Λ x v I' J') = w.1 (jacobian_minor Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end w_arith.witt_homogeneous_certificate.derivation_place_condition
