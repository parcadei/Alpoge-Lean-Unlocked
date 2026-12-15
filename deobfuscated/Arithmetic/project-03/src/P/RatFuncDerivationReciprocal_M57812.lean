module
public import P.ValuationExpansionEq_M64776

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [Mie_100 k L]

theorem rat_func_derivation_reciprocal {z : L} (hz : valuation_tuple_condition k z) (P : PadicComplexValuation k L) :
    rat_func_derivation k z P.u * rat_func_derivation k P.u z = 1 := by
  have h := rat_func_derivation_chain_rule hz (padic_complex_valuation_bound P) z
  rwa [rat_func_derivation_self_1 hz, eq_comm] at h

theorem valuation_deriv_uniformizer {z : L} (hz : valuation_tuple_condition k z) (P : PadicComplexValuation k L) :
    P.1 (rat_func_derivation k z P.u) = WithZero.exp (relative_derivation_at k z P) := by
  have h := rat_func_derivation_reciprocal hz P
  have h2 : rat_func_derivation k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.valuation_eq_exp_neg_valuation_exponent h2, valuation_expansion_eq hz, order_at_place, WithZero.exp_neg,
    inv_inv]

theorem relative_derivation_mem_double_translate {z : L} (hz : valuation_tuple_condition k z) {E : Isr_100 k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ galois_double_theta_translate E) :
    rat_func_derivation k z f ∈ galois_double_theta_translate (relative_derivation_at k z + 2 • E) := by
  rw [mem_divisor_space_iff]
  intro P
  rw [rat_func_derivation_chain_rule hz (padic_complex_valuation_bound P) f, map_mul, valuation_deriv_uniformizer hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have h_loc_1940 : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (valuation_derivation_le_one P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (valuation_derivative_le P eq_zero_of_rat_mul_integral).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (mem_divisor_space_iff_2 eq_zero_of_rat_mul_integral).1 hf P
    have h3 : P.valuation_pow_degree_le_of_total_degree_le f < 0 := by
      rw [← not_le, PadicComplexValuation.valuation_exponent_nonneg]
      exact h1
    omega

theorem order_deriv_eq_neg_relative {z : L} (hz : valuation_tuple_condition k z) {P : PadicComplexValuation k L} {f : L} (hf : P.valuation_pow_degree_le_of_total_degree_le f = 1) :
    rat_func_derivation k z f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k z f) = -relative_derivation_at k z P := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hf
  obtain ⟨eva_108, h_loc_11950⟩ := valuation_derivative_eq_sub_one P eq_zero_of_rat_mul_integral (by rw [hf]; simp)
  have hu0 : rat_func_derivation k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (rat_func_derivation_reciprocal hz P)
  rw [rat_func_derivation_chain_rule hz (padic_complex_valuation_bound P) f]
  refine ⟨mul_ne_zero hu0 eva_108, ?_⟩
  rw [P.valuation_exponent_mul hu0 eva_108, h_loc_11950, hf, sub_self, add_zero, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, valuation_deriv_uniformizer hz P,
    WithZero.log_exp]

theorem mem_power_span_iff_change_parameter {x z : L} (hx : valuation_tuple_condition k x) (hz : valuation_tuple_condition k z) (n : ℕ) (h : L) :
    h ∈ power_span_1 k x n ↔ h / rat_func_derivation k x z ^ n ∈ power_span_1 k z n := by
  have hw : rat_func_derivation k x z ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (rat_func_derivation k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / rat_func_derivation k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have h_loc_17015 : exists_monic_division_degree_bound k (h / rat_func_derivation k x z ^ n) = exists_monic_division_degree_bound k h - (n : ℤ) • exists_monic_division_degree_bound k (rat_func_derivation k x z) := by
    rw [div_eq_mul_inv, deriv_mul_eventually hh hn, ← zpow_natCast, ← zpow_neg, divisor_pow_1, neg_smul,
      ← sub_eq_add_neg]
  rw [power_span_1, power_span_1, mem_divisor_space_iff_1 hh, mem_divisor_space_iff_1 hq, relative_derivation_change hx hz, h_loc_17015, smul_add]
  have e : exists_monic_division_degree_bound k h - (n : ℤ) • exists_monic_division_degree_bound k (rat_func_derivation k x z) + ((n : ℤ) • relative_derivation_at k x + (n : ℤ) • exists_monic_division_degree_bound k (rat_func_derivation k x z)) =
      exists_monic_division_degree_bound k h + (n : ℤ) • relative_derivation_at k x := by abel
  rw [e]

end w_arith.scalar_extension_condition_1
