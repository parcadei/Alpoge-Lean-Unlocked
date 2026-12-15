import P.NumField_ENNReal_M46522

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace FinitePrimeFamily

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem one_le_valuation_max_coordinate {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem binary_monomial_row_nat_abs_le (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (binary_monomial_row p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [binary_monomial_row, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem fiber_step_eq (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ} (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.map_111 (j + 1)).map (cast_int_matrix A.F (binary_monomial_row p (j + 1))) =
      (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - j = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial hp, hidx]
  exact congrArg (fun t => (E.map_111 (j + 1)).map t) (map_binary_monomial_row (Int.castRingHom A.F) p (j + 1))

end FinitePrimeFamily

open FinitePrimeFamily in
theorem prime_condition_of_analytic_bound : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), prime_place_condition_2 := by
  intro h_arg_12820 A k E p j hcop hp hj
  have pos := one_le_valuation_max_coordinate hcop
  have K := h_arg_12820 A (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (generated_sublattice_of_unimodular A E (j + 1)) (pow_ne_zero j (by omega)) (binary_monomial_row_nat_abs_le p j)
  rw [fiber_step_eq A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : scaled_observable_preserves_invariant_tensors (j + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := integral_bound_mono_1 (by omega)
  have h₀ := reciprocal_integral_bound_nonneg (4 * E.arithmetic_compatibility_of_three_comparisons + 1)
  have hK : hilbert_growth_and_card_bound A (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) * (j * ht p) + 2 * scaled_observable_preserves_invariant_tensors (j + 1 + 1) := by
    unfold hilbert_growth_and_card_bound
    rw [ht, fiber_step_eq A E hp j]
    exact K
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
