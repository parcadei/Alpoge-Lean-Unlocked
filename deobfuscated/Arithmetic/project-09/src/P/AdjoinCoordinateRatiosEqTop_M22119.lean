module
public import P.ExistsTranscendenceBasisSubfamily_M04038
public import P.DerivationJacobianNeZero_M51987

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem adjoin_coordinate_ratios_eq_top_1 (P : Pair) (b : Fin (P.M + 1)) :
    IntermediateField.adjoin ℚ (Set.range fun i => P.x i / P.x b) = ⊤ := by
  refine eq_top_iff.2 (P.integral_comparison_eq ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hxi : P.x i = (P.x i / P.x b) / (P.x 0 / P.x b) := by
    rw [P.x_zero]; field_simp [P.x_ne b]
  rw [hxi]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)

theorem jacobian_of_shifted_ratios (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) : ∃ (S : Fin P.n → Fin (P.M + 1)) (e : Fin P.n → Bool),
      P.der_117 (fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) ≠ 0 ∧
        ∀ l, O.valuation (if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) = 1 := by
  set y : Fin (P.M + 1) → P.K := fun i => P.x i / P.x b with hy
  obtain ⟨S, hS⟩ := exists_transcendence_basis_subfamily P y (adjoin_coordinate_ratios_eq_top_1 P b)
  set w : Fin P.n → P.K := fun l => P.x (S l) / P.x b with hw
  have hw0 : ∀ l, w l ≠ 0 := fun l => div_ne_zero (P.x_ne _) (P.x_ne b)
  have h_le_4465 : ∀ l, O.valuation (w l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hb _)
  refine ⟨S, fun l => decide (O.valuation (w l) ≠ 1), ?_, ?_⟩
  · set v : Fin P.n → P.K := fun l =>
      if decide (O.valuation (w l) ≠ 1) then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b with wed_100
    have height_cons_one_le_sum : ∀ l, v l ≠ 0 := by
      intro l
      simp only [wed_100]
      split_ifs with h
      · intro h0
        have h1 := Valuation.map_one_add_of_lt O.valuation
          (lt_of_le_of_ne (h_le_4465 l) (of_decide_eq_true h))
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      · exact hw0 l
    have has_deriv_at_radial_eval : ∀ l j, P.aev_100 j (v l) = P.aev_100 j (w l) := by
      intro l j
      simp only [wed_100, hw]
      split_ifs
      · rw [map_add, Derivation.map_one_eq_zero, zero_add]
      · rfl
    have h_loc_21243 : (Matrix.of fun i j => P.aev_100 j (v i) / v i) =
        Matrix.diagonal (fun l => w l / v l) * Matrix.of fun i j => P.aev_100 j (w i) / w i := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, has_deriv_at_radial_eval]
      field_simp [height_cons_one_le_sum i, hw0 i]
    have exh_100 : P.der_117 v = (∏ l, w l / v l) * P.der_117 w := by
      simp only [Pair.der_117]
      rw [h_loc_21243, Matrix.det_mul, Matrix.det_diagonal]
    rw [exh_100]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (hw0 l) (height_cons_one_le_sum l))
      (derivation_jacobian_ne_zero P hS)
  · intro l
    by_cases h : O.valuation (w l) = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      exact h
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact Valuation.map_one_add_of_lt O.valuation (lt_of_le_of_ne (h_le_4465 l) h)

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
