module
public import P.ValuationExpansionEq_M64776

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem derivation_char_pow_eq_zero (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem neg_order_le_of_valuation_le (P : PadicComplexValuation k F) {f : F} (eq_zero_of_rat_mul_integral : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.valuation_pow_degree_le_of_total_degree_le f ≤ n := by
  rwa [PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P eq_zero_of_rat_mul_integral, WithZero.exp_le_exp] at hf

variable {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F)
include hx

theorem valuation_derivation_eq (f : F) :
    P.1 (rat_func_derivation k x f) = P.1 (rat_func_derivation k P.u f) * WithZero.exp (relative_derivation_at k x P) := by
  have hu := padic_complex_valuation_bound P
  have eva_108 : rat_func_derivation k P.u x ≠ 0 := (parameter_iff_derivation_ne_zero hu).1 hx
  rw [rat_func_derivation_chain_rule hu hx f, map_mul, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P eva_108, valuation_expansion_eq hx, order_at_place, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem valuation_deriv_le_of_integral {f : F} (hf : P.1 f ≤ 1) :
    P.1 (rat_func_derivation k x f) ≤ WithZero.exp (relative_derivation_at k x P) := by
  rw [valuation_derivation_eq hx P]
  simpa using mul_le_mul_left (valuation_derivation_le_one P hf) (WithZero.exp (relative_derivation_at k x P))

theorem valuation_derivation_le_exp {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (rat_func_derivation k x f) ≤ WithZero.exp (n + 1 + relative_derivation_at k x P) := by
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp
  have h1 := neg_order_le_of_valuation_le P eq_zero_of_rat_mul_integral hf
  rw [valuation_derivation_eq hx P, WithZero.exp_add]
  gcongr
  exact (valuation_derivative_le P eq_zero_of_rat_mul_integral).trans (WithZero.exp_le_exp.2 (by omega))

theorem valuation_derivation_eq_mul_exp {f : F} (hf : ((P.valuation_pow_degree_le_of_total_degree_le f : ℤ) : k) ≠ 0) :
    P.1 (rat_func_derivation k x f) = P.1 f * WithZero.exp (1 + relative_derivation_at k x P) := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hf
  obtain ⟨hd, h_loc_11950⟩ := valuation_derivative_eq_sub_one P eq_zero_of_rat_mul_integral hf
  rw [valuation_derivation_eq hx P, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P hd, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P eq_zero_of_rat_mul_integral, h_loc_11950, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem derivation_valuation_le_of_char (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (rat_func_derivation k x f) ≤ WithZero.exp ((p : ℤ) * a + relative_derivation_at k x P) := by
  rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
  · simp
  have h1 := neg_order_le_of_valuation_le P eq_zero_of_rat_mul_integral hf
  obtain ⟨-, hu1, hu0⟩ := PadicComplexValuation.uniformizer_spec P
  set v := f * P.u ^ ((p : ℤ) * a) with h_arg_13349
  have height_cons_one_le_sum : v ≠ 0 := mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, h_arg_13349, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← PadicComplexValuation.valuation_exponent_nonneg, h_arg_13349, PadicComplexValuation.valuation_exponent_mul P eq_zero_of_rat_mul_integral (zpow_ne_zero _ hu0), PadicComplexValuation.valuation_exponent_zpow_1, hu1]
    omega
  have hD : rat_func_derivation k P.u f = (P.u ^ (-a)) ^ p * rat_func_derivation k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, derivation_char_pow_eq_zero p, smul_zero, add_zero, smul_eq_mul]
  rw [valuation_derivation_eq hx P, hD, map_mul, hcp, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P (zpow_ne_zero _ hu0), PadicComplexValuation.valuation_exponent_zpow_1,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (valuation_derivation_le_one P hv1) (WithZero.exp ((p : ℤ) * a))

end w_arith.scalar_extension_condition_1
