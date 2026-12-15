module
public import P.ResidueMapMulConstant_M92139

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem residue_change_of_variable {x t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) (P : PadicComplexValuation k F)
    (h : F) : exists_surjective_residue_map_1 k t P h = exists_surjective_residue_map_1 k x P (h * rat_func_derivation k x t) := by
  unfold exists_surjective_residue_map_1
  rw [rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hx t]
  congr 1
  ring

private theorem residue_change_parameter {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) (h : F) :
    exists_surjective_residue_map_1 k x P h = exists_surjective_residue_map_1 k P.u P (h * rat_func_derivation k P.u x) :=
  residue_change_of_variable (padic_complex_valuation_bound P) hx P h

private theorem residue_eq_zero_of_integral (P : PadicComplexValuation k F) {g : F} (hg : P.1 g ≤ 1) :
    exists_surjective_residue_map_1 k P.u P g = 0 :=
  residue_eq_zero_of_derivative_bound (padic_complex_valuation_bound P) P (by
    rw [rat_func_derivation_self_1 (padic_complex_valuation_bound P), mul_one]
    exact hg)

private theorem residue_monomial_eq_zero (P : PadicComplexValuation k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    exists_surjective_residue_map_1 k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [residue_map_mul_constant (padic_complex_valuation_bound P), residue_uniformizer_zpow]
  simp [hn]

private theorem residue_derivative_eq_zero_of_bound (P : PadicComplexValuation k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → exists_surjective_residue_map_1 k P.u P (rat_func_derivation k P.u f) = 0 := by
  have hsep := padic_complex_valuation_bound P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact residue_eq_zero_of_integral P (valuation_derivation_le_one P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have h_loc_16477 : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [h_loc_16477, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.from_spec_eval_of_is_affine_open hf
        rw [← P.valuation_factor_pos_of_finite (mul_ne_zero h0 hu0), P.valuation_exponent_mul h0 hu0, P.uniformizer_spec.2.1] at hlt
        exact (P.valuation_exponent_nonneg _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : rat_func_derivation k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, rat_func_derivation_self_1 hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, residue_factorization_add hsep, ih g hreg, hd,
      residue_monomial_eq_zero P _ (by omega), add_zero]

private theorem residue_derivative_eq_zero_1 (P : PadicComplexValuation k F) (f : F) :
    exists_surjective_residue_map_1 k P.u P (rat_func_derivation k P.u f) = 0 := by
  refine residue_derivative_eq_zero_of_bound P (-P.valuation_pow_degree_le_of_total_degree_le f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.valuation_exponent_nonneg, P.valuation_exponent_mul hf (pow_ne_zero _ P.uniformizer_spec.2.2), ← zpow_natCast, P.valuation_exponent_zpow_1,
      P.uniformizer_spec.2.1]
    omega

theorem residue_log_derivative_eq_order {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) :
    exists_surjective_residue_map_1 k x P (rat_func_derivation k x f / f) = (P.valuation_pow_degree_le_of_total_degree_le f : k) := by
  have hsep := padic_complex_valuation_bound P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  set m := P.valuation_pow_degree_le_of_total_degree_le f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.valuation_eq_exp_neg_valuation_exponent hw0, hw, P.valuation_exponent_mul hf (zpow_ne_zero _ hu0), P.valuation_exponent_zpow_1, P.uniformizer_spec.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have exh_100 : rat_func_derivation k P.u f / f =
      rat_func_derivation k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, rat_func_derivation_self_1 hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [residue_change_parameter hx, ← mul_div_right_comm, mul_comm,
    ← rat_func_derivation_chain_rule hsep hx f, exh_100, residue_factorization_add hsep, residue_map_mul_constant hsep, residue_uniformizer_zpow,
    residue_eq_zero_of_integral P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact valuation_derivation_le_one P hwv.le

theorem residue_derivative_eq_zero {x : F} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) (f : F) :
    exists_surjective_residue_map_1 k x P (rat_func_derivation k x f) = 0 := by
  rw [residue_change_parameter hx, mul_comm, ← rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hx f]
  exact residue_derivative_eq_zero_1 P f

end IntermediateFieldArithmetic
