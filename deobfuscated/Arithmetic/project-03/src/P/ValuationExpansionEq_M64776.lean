module
public import P.RatFuncDerivationSelf_M67968

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem valuation_uniformizer_zpow (P : PadicComplexValuation k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem rat_func_derivation_reciprocal {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) :
    rat_func_derivation k P.u x * rat_func_derivation k x P.u = 1 := by
  rw [← rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hx, rat_func_derivation_self_1 (padic_complex_valuation_bound P)]

private theorem order_at_place_eq_neg_order_deriv {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) :
    order_at_place k x P = -P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k x P.u) := by
  have h := rat_func_derivation_reciprocal hx P
  have h1 : rat_func_derivation k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : rat_func_derivation k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.valuation_exponent_mul h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.order_constant_eq_zero] at this
  rw [order_at_place]
  omega

theorem valuation_expansion_eq {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) : relative_derivation_at k x P = order_at_place k x P := by
  have hd : rat_func_derivation k x ≠ 0 := fun e => by
    simpa [e] using rat_func_derivation_self_1 hx
  obtain ⟨W, hW⟩ := exists_frame_of_nonzero_derivation hd
  have hfin : (Function.support fun P : PadicComplexValuation k F => order_at_place k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, order_at_place_eq_neg_order_deriv hx Q] using hQ
  simp only [relative_derivation_at, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem relative_derivation_change {x t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) :
    relative_derivation_at k t = relative_derivation_at k x + exists_monic_division_degree_bound k (rat_func_derivation k x t) := by
  ext P
  have h1 : rat_func_derivation k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (rat_func_derivation_reciprocal hx P)
  have h2 : rat_func_derivation k x t ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 ht
  rw [Finsupp.add_apply, valuation_expansion_eq hx, valuation_expansion_eq ht, local_order_eq_valuation_exponent, order_at_place, order_at_place,
    rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hx, P.valuation_exponent_mul h1 h2]

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem exists_unit_mul_uniformizer_pow_2 (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.valuation_pow_degree_le_of_total_degree_le f := by
  refine ⟨f * P.u ^ (-P.valuation_pow_degree_le_of_total_degree_le f), ?_, ?_⟩
  · rw [map_mul, valuation_uniformizer_zpow, P.valuation_eq_exp_neg_valuation_exponent hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.uniformizer_spec.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem valuation_derivation_le_one (P : PadicComplexValuation k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (rat_func_derivation k P.u f) ≤ 1 := by
  have := linear_map_bracket_condition (rat_func_derivation k P.u) P hf
  rwa [rat_func_derivation_self_1 (padic_complex_valuation_bound P), map_one] at this

private theorem derivation_unit_mul_pow (P : PadicComplexValuation k F) (w : F) (n : ℤ) :
    rat_func_derivation k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * rat_func_derivation k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, rat_func_derivation_self_1 (padic_complex_valuation_bound P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem valuation_derivative_le (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) :
    P.1 (rat_func_derivation k P.u f) ≤ WithZero.exp (1 - P.valuation_pow_degree_le_of_total_degree_le f) := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_pow_2 P hf
  conv_lhs => rw [hfw]
  rw [derivation_unit_mul_pow]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub]
    exact mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)
  · rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (valuation_derivation_le_one P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem valuation_derivative_eq_sub_one (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) (hn : (P.valuation_pow_degree_le_of_total_degree_le f : k) ≠ 0) :
    rat_func_derivation k P.u f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u f) = P.valuation_pow_degree_le_of_total_degree_le f - 1 := by
  obtain ⟨w, hw, hfw⟩ := exists_unit_mul_uniformizer_pow_2 P hf
  have h1 : P.1 (algebraMap k F (P.valuation_pow_degree_le_of_total_degree_le f : k) * w * P.u ^ (P.valuation_pow_degree_le_of_total_degree_le f - 1)) =
      WithZero.exp (1 - P.valuation_pow_degree_le_of_total_degree_le f) := by
    rw [map_mul, map_mul, hw, mul_one, valuation_uniformizer_zpow, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.valuation_pow_degree_le_of_total_degree_le f * rat_func_derivation k P.u w) < WithZero.exp (1 - P.valuation_pow_degree_le_of_total_degree_le f) := by
    rw [map_mul, valuation_uniformizer_zpow]
    exact (mul_le_of_le_one_right' (valuation_derivation_le_one P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have wed_100 : P.1 (rat_func_derivation k P.u f) = WithZero.exp (1 - P.valuation_pow_degree_le_of_total_degree_le f) := by
    conv_lhs => rw [hfw]
    rw [derivation_unit_mul_pow, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : rat_func_derivation k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at wed_100
    exact WithZero.exp_ne_zero wed_100.symm
  refine ⟨h0, ?_⟩
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, wed_100, WithZero.log_exp]
  omega

end IntermediateFieldArithmetic
