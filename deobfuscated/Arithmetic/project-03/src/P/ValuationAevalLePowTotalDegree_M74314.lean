module
public import P.ResidueZpowParameter_M03688

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
private lemma place_algebra_map_le_one_2 (b : PadicComplexValuation k F) (c : k) : b.1 (algebraMap k F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [b.2.2 c hc]

omit [IsAlgClosed k] [Mie_100 k F] in
private lemma valuation_eq_exp_one_of_order_neg_one {b : PadicComplexValuation k F} {t : F} (hb : b.valuation_pow_degree_le_of_total_degree_le t = -1) :
    b.1 t = WithZero.exp 1 := by
  have h0 : b.1 t ≠ 0 := by
    intro h
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h] at hb
  unfold PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le at hb
  rw [← WithZero.exp_log h0]
  congr 1
  omega

omit [IsAlgClosed k] [Mie_100 k F] in
private lemma valuation_aeval_le_pow_total_degree {b : PadicComplexValuation k F} {t : F} (ht : b.1 t = WithZero.exp 1) (Q : k[X])
    {m : ℕ} (hQ : Q.natDegree ≤ m) : b.1 (aeval t Q) ≤ WithZero.exp (m : ℤ) := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hi' : i ≤ m := by
    have := Finset.mem_range.1 hi
    omega
  rw [Algebra.smul_def, map_mul, map_pow, ht, ← WithZero.exp_nsmul]
  calc b.1 (algebraMap k F (Q.coeff i)) * WithZero.exp (i • (1 : ℤ))
      ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
        mul_le_mul' (place_algebra_map_le_one_2 b _) le_rfl
    _ ≤ WithZero.exp (m : ℤ) := by
        rw [one_mul, WithZero.exp_le_exp]
        simpa using hi'

omit [IsAlgClosed k] [Mie_100 k F] in
private lemma valuation_aeval_monic {b : PadicComplexValuation k F} {t : F} (ht : b.1 t = WithZero.exp 1) {B : k[X]}
    (hB : B.Monic) : b.1 (aeval t B) = WithZero.exp (B.natDegree : ℤ) := by
  have ten_101 : b.1 (t ^ B.natDegree) = WithZero.exp (B.natDegree : ℤ) := by
    rw [map_pow, ht, ← WithZero.exp_nsmul]
    simp
  have hlt : b.1 (∑ i ∈ Finset.range B.natDegree, algebraMap k F (B.coeff i) * t ^ i) <
      b.1 (t ^ B.natDegree) := by
    rw [ten_101]
    refine Valuation.map_sum_lt _ (by simp) fun i hi => ?_
    rw [map_mul, map_pow, ht, ← WithZero.exp_nsmul]
    calc b.1 (algebraMap k F (B.coeff i)) * WithZero.exp (i • (1 : ℤ))
        ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
          mul_le_mul' (place_algebra_map_le_one_2 b _) le_rfl
      _ < WithZero.exp (B.natDegree : ℤ) := by
          rw [one_mul, WithZero.exp_lt_exp]
          simpa using Finset.mem_range.1 hi
  conv_lhs => rw [hB.as_sum]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [Valuation.map_add_eq_of_lt_left _ hlt, ten_101]

private lemma residue_aeval_eq_zero_of_negative_order {t : F} (ht : valuation_tuple_condition k t) {b : PadicComplexValuation k F} (hb : b.valuation_pow_degree_le_of_total_degree_le t < 0)
    (q : k[X]) : exists_surjective_residue_map_1 k t b (aeval t q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, residue_factorization_add ht, hp, hq, add_zero]
  | monomial n a =>
    rw [aeval_monomial, residue_map_mul_constant ht, ← zpow_natCast, residue_zpow ht _ _ hb]
    simp [show (n : ℤ) ≠ -1 by omega]

theorem residue_eq_neg_remainder_coeff {t : F} (ht : valuation_tuple_condition k t) {b : PadicComplexValuation k F} (hb : b.valuation_pow_degree_le_of_total_degree_le t = -1)
    (N : k[X]) {B : k[X]} (hB : B.Monic) :
    exists_surjective_residue_map_1 k t b (aeval t N / aeval t B) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  have hB0 : aeval t B ≠ 0 := fun h => ht.1 ⟨B, hB.ne_zero, h⟩
  have hvt := valuation_eq_exp_one_of_order_neg_one hb
  have exc_101 : t ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hvt
    exact WithZero.exp_ne_zero hvt.symm
  have hsplit : aeval t N / aeval t B = aeval t (N %ₘ B) / aeval t B + aeval t (N /ₘ B) := by
    conv_lhs => rw [← modByMonic_add_div N B]
    rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hB0]
  rw [hsplit, residue_factorization_add ht, residue_aeval_eq_zero_of_negative_order ht (by omega), add_zero]
  rcases Nat.eq_zero_or_pos B.natDegree with hn | hn
  · obtain rfl : B = 1 := (Polynomial.Monic.natDegree_eq_zero hB).1 hn
    have := residue_map_mul_constant ht b 0 0
    simpa [modByMonic_one] using this
  · have h_loc_23105 : ∀ j, B.natDegree ≤ j → (N %ₘ B).coeff j = 0 := fun j hj =>
      coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt N hB).trans_le
        (by rw [degree_eq_natDegree hB.ne_zero]; exact_mod_cast hj))
    set c := (N %ₘ B).coeff (B.natDegree - 1) with hc
    have h_le_3407 : (X * (N %ₘ B) - C c * B).natDegree ≤ B.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_C_mul]
      by_cases hm' : m + 1 = B.natDegree
      · rw [hm', hB.coeff_natDegree, mul_one, show m = B.natDegree - 1 by omega, sub_self]
      · rw [h_loc_23105 m (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hlo_102 : aeval t (N %ₘ B) / aeval t B = algebraMap k F c * t ^ (-1 : ℤ) +
        aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, zpow_neg, zpow_one]
      field_simp
      ring
    have h_loc_18716 : b.1 (aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) * rat_func_derivation k b.u t) ≤ 1 := by
      have h1 := valuation_aeval_le_pow_total_degree hvt _ h_le_3407
      have h2 := valuation_derivative_le b exc_101
      rw [hb] at h2
      rw [map_mul, map_div₀, map_mul, hvt, valuation_aeval_monic hvt hB, div_eq_mul_inv]
      calc _ ≤ WithZero.exp ((B.natDegree - 1 : ℕ) : ℤ) *
            (WithZero.exp 1 * WithZero.exp (B.natDegree : ℤ))⁻¹ * WithZero.exp (1 - -1) :=
            mul_le_mul' (mul_le_mul' h1 le_rfl) h2
        _ = 1 := by
            rw [← WithZero.exp_add, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_add,
              ← WithZero.exp_zero]
            congr 1
            push_cast [Nat.cast_sub hn]
            ring
    rw [hlo_102, residue_factorization_add ht, residue_map_mul_constant ht, residue_zpow ht _ _ (by omega),
      residue_eq_zero_of_derivative_bound ht _ h_loc_18716, hb]
    simp

end w_arith.scalar_extension_condition_1
