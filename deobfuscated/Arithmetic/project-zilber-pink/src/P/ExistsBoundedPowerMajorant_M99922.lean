import P.ReductionBounds_M55320

set_option autoImplicit false
namespace PolynomialMethods.number_field_polynomial_bound
open NumberFieldPolynomials_5
theorem exists_bounded_power_majorant_1 {f : ℕ → ℕ} (a : finite_scale_index.indexed_polynomial_row.AlgebraicFunctions.weighted_norm_bound f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (field_comparison_of_weight_bound p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (absolute_value_comparison_of_extension_tests p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem sum_infinite_log_nat_cast {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem abs_lie_matrix_entry_le {D : finite_scale_index.IsHypersurfacePresentation} {R : ℕ} (h : NumberFieldPolynomials_5.PolynomialExpressionBound D R) (i k) : |finite_scale_index.scaled_mul_mem_filtration D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_infinite_log_nat_cast fun a => (Finset.abs_sum_le_sum_abs _ _).trans (sum_infinite_log_nat_cast fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def scaled_matrix_action_1 (D : finite_scale_index.IsHypersurfacePresentation) (P : finite_scale_index.matrix_transformation_group D.n) (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : finite_scale_index.unlikely_intersection_height_bound ∧ 0 < c => h.1 D P c h.2
end PolynomialMethods.number_field_polynomial_bound
