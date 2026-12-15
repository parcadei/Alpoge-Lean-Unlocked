import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem int_polynomial_aeval_mem_subring {L : Type} [Field L] (S : Subring L) (p : ℤ[X]) (x : L)
    (hx : x ∈ S) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | monomial n a _ =>
    simpa using S.mul_mem (intCast_mem S a) (S.pow_mem hx (n + 1))

theorem marked_geometric_fiber_exists : marked_geometric_fiber := by
  intro L _ D O G x y hx hy hG h2 ⟨i, hi, wed_100⟩
  have h_mem_1407 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have h_le_3845 : y ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have nonvanishing_on_closed_ball_of_frequently : ∀ p : ℤ[X], aeval x p ∈ Subfield.closure ({x, y} : Set L) := fun p =>
    int_polynomial_aeval_mem_subring (Subfield.closure _).toSubring p x h_mem_1407
  have hint : ∀ p : ℤ[X], O.valuation (aeval x p) ≤ 1 := fun p =>
    (O.valuation_le_one_iff _).2 (int_polynomial_aeval_mem_subring O.toSubring p x hx)
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hy1 : O.valuation y ≤ 1 := by
    have : O.valuation y ^ 2 ≤ 1 := by rw [← map_pow, hG]; exact hint G
    exact (pow_le_one_iff two_ne_zero).1 this
  have hlo_117 : 2 * y * D y = aeval x (derivative G) * D x := by
    have := congrArg D hG
    rw [Derivation.leibniz_pow, Derivation.map_aeval] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    norm_num at this
    linear_combination this
  by_cases hne_103 : D x = 0
  · exact ⟨x, h_mem_1407, by simp [hne_103]⟩
  by_cases hc : O.valuation y ≤ O.valuation (aeval x (derivative G))
  · refine ⟨y, h_le_3845, ?_⟩
    have h_le_6587 : (2 : L) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have e1 : D y / y = aeval x (derivative G) * D x / (2 * (y * y)) := by
      rw [← hlo_117]; field_simp
    have e2 : 1 / y * D x = D x * y / (y * y) := by field_simp
    simp only [e1, e2, map_div₀, map_mul, h2, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    rw [mul_comm (O.valuation (aeval x (derivative G)))]
    exact mul_le_mul_right hc _
  push Not at hc
  rcases i with _ | _ | _ | i
  · simp only [Function.iterate_zero, id] at wed_100
    have h_loc_9324 : O.valuation y = 1 := by
      refine le_antisymm hy1 ?_
      by_contra hlt
      push Not at hlt
      have : O.valuation y ^ 2 < 1 := pow_lt_one' hlt two_ne_zero
      rw [← map_pow, hG, wed_100] at this
      exact lt_irrefl 1 this
    refine ⟨x, h_mem_1407, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hne_103 (map_zero D)
    have hvx : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    rw [map_mul, one_div, map_inv₀, h_loc_9324, inv_one, one_mul, map_div₀, le_div_iff₀ hvx]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at wed_100
    exact absurd (hc.trans_le hy1) (by rw [wed_100]; exact lt_irrefl 1)
  · simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id] at wed_100
    have h_loc_2606 : D (aeval x (derivative G)) = aeval x (derivative (derivative G)) * D x := by
      rw [Derivation.map_aeval, smul_eq_mul]
    have eva_108 : aeval x (derivative (derivative G)) ≠ 0 := by
      intro h'; rw [h', map_zero] at wed_100; exact zero_ne_one wed_100
    have hg0 : aeval x (derivative G) ≠ 0 := by
      intro h; apply hne_103
      have : aeval x (derivative (derivative G)) * D x = 0 := by rw [← h_loc_2606, h, map_zero]
      exact (mul_eq_zero.1 this).resolve_left eva_108
    have h_loc_4404 : 0 < O.valuation (aeval x (derivative G)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
    refine ⟨aeval x (derivative G), nonvanishing_on_closed_ball_of_frequently _, ?_⟩
    simp only [h_loc_2606, map_div₀, map_mul, wed_100, one_mul, one_div, map_inv₀]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right ((inv_le_inv₀ (zero_lt_iff.2 hvy) h_loc_4404).2 hc.le) _
  · omega

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
