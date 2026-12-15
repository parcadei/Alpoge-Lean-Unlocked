import P.RadicalMapMaximalIdealOfReducedFibers_M20961
import P.WeightedCoordinateLeftInverse_M63942

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.RelativeForm_1 w_arith.RelativeForm_1.polynomial_height_condition_37 finite_place_coordinate_bound
open w_arith.One (lead local_section_absolute_value_condition)

namespace is_polynomial_constraint
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem valuative_matrix_entry_bound {w : FinitePlace F} {κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_loc_1720 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (valuative_matrix κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := weighted_coordinate_left_inverse (Int.cast_ne_zero.2 (h_loc_1720 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [valuative_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, weighted_coordinate_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact finite_prime_value_le_one w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [valuative_matrix, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem valuation_cover_entries_le_one (h_arg_12522 : local_section_absolute_value_condition) (h_arg_9445 : absolute_value_comparison_1) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).2 i k) ≤ 1 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · set τ := matrix_row_equiv w M
    obtain ⟨Y, B, h_loc_22259⟩ := h_arg_9445 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => matrix_factorization_condition M τ p.1 p.2) ⟨(Y, B), h_loc_22259⟩
    have hτ : ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_arg_12522 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end is_polynomial_constraint
open is_polynomial_constraint

theorem polynomial_constraint_holds : is_polynomial_constraint := by
  intro h_arg_12522 h_arg_9445 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_loc_11874, h_loc_17422, -, huw, parabolic_lie_automorphism_exp_of_nilpotent_ad, bounded_field_representation_one⟩ := hfin w
  have h_mem_1062 := (hu false).1
  obtain ⟨h_loc_8965, horder⟩ := hC.2.1 (d.κ₁ w) h_loc_11874
    fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j)
  replace h_loc_8965 : ch.shape (d.finite_place_index ch w) = d.κ₁ w := h_loc_8965
  replace horder : ch.order (d.finite_place_index ch w) =
      fun j : Fin (s + 1) => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (valuative_matrix (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    valuative_matrix_entry_bound h_mem_1062 huw h_loc_11874.2.2 fun h => (bounded_field_representation_one h).2
  have hM : ∀ (sec_103 : ℕ) l transfer_of_algebraic_independent_images, w (d.indexed_valuation_matrix ch (d.κ₁ w) sec_103 l transfer_of_algebraic_independent_images) ≤ 1 := by
    intro sec_103 l transfer_of_algebraic_independent_images
    simp only [NumberFieldBoundParameters.indexed_valuation_matrix, h_loc_17422, NumberFieldBoundParameters.bool_scalar, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (transfer_of_algebraic_independent_images : ℕ) < sec_103 ∧ (transfer_of_algebraic_independent_images : ℕ) < s
    · simpa [Matrix.mul_apply, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk] using (hMin.2.2.1 l ⟨transfer_of_algebraic_independent_images, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk] using hΦ l (ch.π sec_103 transfer_of_algebraic_independent_images)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldBoundParameters.chart_matrix_pair, h_loc_8965, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact valuation_cover_entries_le_one h_arg_12522 h_arg_9445 (fun x y => w.add_le x y) (hM j₀)
  have h_loc_7991 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using huw
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using (parabolic_lie_automorphism_exp_of_nilpotent_ad l).1
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (parabolic_lie_automorphism_exp_of_nilpotent_ad l).2 using 2
    by_cases valuation_condition_of_analytic_hypotheses : (d.κ₁ w).kind = 2 <;>
      simp only [valuation_condition_of_analytic_hypotheses, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_mem_1062, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, NumberFieldBoundParameters.bool_scalar, h_loc_8965, h_loc_17422]
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using h_loc_7991.2 q.1 q.2

end w_arith.FixedDegree_1
