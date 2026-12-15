import P.CastIntMatrixMul_M33068
import P.HasAnalyticBound_M56708
import P.IntegralFiltrationAtInfty_M29951

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Matrix

namespace has_analytic_bound

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem left_projection_mul_from_rows_1 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    left_projection_matrix κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, left_projection_matrix]

theorem right_projection_mul_from_rows (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem nat_abs_from_rows_le [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem cast_stacked_matrix_difference (A : MaskedCoefficientBounds) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ) ≤
      int_102.Sub.exi_108 (cast_int_matrix A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - cast_int_matrix A.F (c • inr_matrix κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arithmeticAction_1 A.M.W (cast_int_matrix A.F t) x = 0 := (Submodule.mem_bot A.F).1 (int_102.Sub.mem_matrix_preimage_iff.1 hx.2)
  refine int_102.Sub.mem_matrix_preimage_iff.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [matrix_action_sub, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [binary_map_apply_eq_sum, Pi.zero_apply, cast_int_matrix, Matrix.map_apply] at this
    simpa [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix] using this
  · simp only [binary_map_apply_eq_sum, cast_int_matrix, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inr_matrix, one_apply]

end has_analytic_bound

open has_analytic_bound in
theorem analytic_bound_of_congruence (mul : valued_extension_condition_1.arithmetic_prime_bound_3) (prime_degree_bounds_map_cast_int_matrix : valued_extension_condition_1.has_prime_above) (proj : valued_extension_condition_1.sum_index_log_bound)
    (smul : valued_extension_condition_1.hilbert_growth_at_scaled_inr) (congr : valued_extension_condition_1.prime_distribution_hypothesis) : has_analytic_bound := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change valued_extension_condition_1.hilbert_growth_and_card_bound A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have exists_det_difference_representation : A.B.toNormalizedMeasureAction.GeneratedSublattice (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) :=
    int_102.GeneratedSublattice.inf hS (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot κ))
  have hmul := mul A (left_projection_matrix κ ι) g S hS
  rw [left_projection_mul_from_rows_1, congr A g ((q : ℤ) • inr_matrix κ ι) _ (cast_stacked_matrix_difference A t _ S),
      smul A _ _ exists_det_difference_representation hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have h_loc_2541 := prime_degree_bounds_map_cast_int_matrix A g (fromCols 0 1) (q : ℤ) q S hS hq' (right_projection_mul_from_rows t _)
      (nat_abs_from_rows_le ht)
  have h_loc_11894 := proj A (S.map (cast_int_matrix A.F g)) (int_102.GeneratedSublattice.map _ hS)
  have hrows := has_hilbert_growth.matrix_bound_le_of_row_sparse (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := has_hilbert_growth.mul_log_le_integral_bound (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := has_hilbert_growth.mul_log_two_le_integral_bound (Fintype.card (κ ⊕ ι))
  rw [Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix A.F t) S, add_mul] at h_loc_2541
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open w_arith.AllDegreesForm_1

namespace unimodular_tuple_degree_lower_bound

theorem log_two_mul_mul_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end unimodular_tuple_degree_lower_bound

theorem prime_bound_of_recursive_weight (recursive_weight_bound : NumberFieldPrimeMeasures.number_field_prime_condition_8) : unimodular_tuple_degree_lower_bound := by
  intro A k E e he hR
  have h := recursive_weight_bound A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := unimodular_tuple_degree_lower_bound.log_two_mul_mul_nonneg E.H E.arithmetic_compatibility_of_three_comparisons hR
  have hsq : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions

end

end
