module
public import P.FrobeniusCoordinatesUnique_M83739
public import P.ValuationSubResidueLogDerivLeOne_M56218
public import P.ValuationUniformizerZpow_M88252
public import P.FiniteDimensionalOfTranscendentalEleme_M76169
public import P.ExistsResidueSpecializationOfValuation_M13646
public import P.AnalyticBidiscBound_M84782

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

theorem valuation_shift_mul_deriv_le (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : valuation_tuple_condition k w)
    (Q : PadicComplexValuation k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * rat_func_derivation k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (field_shift p w h * rat_func_derivation k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : rat_func_derivation k Q.u w ≠ 0 := (parameter_iff_derivation_ne_zero (padic_complex_valuation_bound Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : field_shift p w h = 0 := by
      have e := field_shift_add p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : field_shift p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := order_le_shift_add_order p hw Q h0 hc
  rw [order_at_place] at key
  rw [Q.valuation_eq_exp_neg_valuation_exponent (mul_ne_zero h0 hd), Q.valuation_exponent_mul h0 hd] at hh
  rw [Q.valuation_eq_exp_neg_valuation_exponent (mul_ne_zero hc hd), Q.valuation_exponent_mul hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.valuation_pow_degree_le_of_total_degree_le h + Q.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section square_corner_absolute_value_condition

variable {x : F} [Mie_100 k k⟮x⟯] {w : k⟮x⟯} (hwK : valuation_tuple_condition k w) (h_loc_15996 : valuation_tuple_condition k (w : F))
  (b : PadicComplexValuation k k⟮x⟯)

def coefficient_linear_form : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset,
      exists_surjective_residue_map_1 k (w : F) Q h - exists_surjective_residue_map_1 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [residue_factorization_add h_loc_15996, Finset.sum_add_distrib, map_add, residue_factorization_add hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, residue_map_mul_constant hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [residue_map_mul_constant h_loc_15996, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem trace_residue_difference (h : F) : coefficient_linear_form hwK h_loc_15996 b h =
    ∑ Q ∈ ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset,
      exists_surjective_residue_map_1 k (w : F) Q h - exists_surjective_residue_map_1 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem local_contribution_eq_zero_of_order_one (hb : b.valuation_pow_degree_le_of_total_degree_le w = 1) {h : F}
    (hh : ∀ Q : PadicComplexValuation k F, (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_residue_specialization Q = b →
      Q.1 (h * rat_func_derivation k Q.u (w : F)) ≤ 1) : coefficient_linear_form hwK h_loc_15996 b h = 0 := by
  rw [trace_residue_difference]
  rw [Finset.sum_eq_zero fun Q hQ => residue_eq_zero_of_derivative_bound h_loc_15996 Q
    (hh Q ((DifferentialLieComparison.exists_finite_field_parameters _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine residue_eq_zero_of_derivative_bound hwK b ?_
  rw [map_mul]
  exact mul_le_one' (exists_residue_specialization_of_valuation w hwK h_loc_15996 b hb h hh)
    (valuation_derivation_le_one b ((b.valuation_exponent_nonneg w).1 (by omega)))

theorem residue_sum_derivation_eq_zero (G : F) : coefficient_linear_form hwK h_loc_15996 b (rat_func_derivation k (w : F) G) = 0 := by
  rw [trace_residue_difference]
  rw [Finset.sum_eq_zero fun Q _ => residue_derivative_eq_zero h_loc_15996 Q G, trace_derivation w hwK h_loc_15996,
    residue_derivative_eq_zero hwK, sub_zero]

theorem residue_sum_log_derivative_eq_zero {f : F} (hf : f ≠ 0) :
    coefficient_linear_form hwK h_loc_15996 b (rat_func_derivation k (w : F) f / f) = 0 := by
  rw [trace_residue_difference]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := factorial_exp_ne_zero (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)) hf
  have wed_100 : b.valuation_pow_degree_le_of_total_degree_le (Algebra.norm k⟮x⟯ f) = _ := valuation_exponent_sum_over_extensions (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => residue_log_derivative_eq_order h_loc_15996 Q hf, trace_log_derivative w hwK h_loc_15996 hf,
    residue_log_derivative_eq_order hwK b hN, sub_eq_zero, wed_100]
  push_cast
  rfl

theorem residue_sum_shift_pow (p : ℕ) [Fact p.Prime] [CharP F p] (hx : valuation_tuple_condition k x) (h : F) :
    coefficient_linear_form hwK h_loc_15996 b h = coefficient_linear_form hwK h_loc_15996 b (field_shift p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [trace_residue_difference, trace_residue_difference]
  rw [sub_pow_char, sum_pow_char, trace_field_shift p hx w hwK h_loc_15996,
    residue_shift_pow_prime p hwK]
  simp only [residue_shift_pow_prime p h_loc_15996]

theorem derivation_valuation_estimate (hx : valuation_tuple_condition k x) (hb : b.valuation_pow_degree_le_of_total_degree_le w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : PadicComplexValuation k F, (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_residue_specialization Q = b →
      Q.1 (h * rat_func_derivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → coefficient_linear_form hwK h_loc_15996 b h = 0
  | 0, h, hh => local_contribution_eq_zero_of_order_one hwK h_loc_15996 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := exists_log_derivative_approximation h_loc_15996
        ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := local_contribution_eq_zero_of_order_one hwK h_loc_15996 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, residue_sum_log_derivative_eq_zero hwK h_loc_15996 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := exists_derivative_approximation h_loc_15996
          ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := derivation_valuation_estimate hx hb (M + 1) (h - rat_func_derivation k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, residue_sum_derivation_eq_zero, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [residue_sum_shift_pow hwK h_loc_15996 b (ringChar k) hx h,
          derivation_valuation_estimate hx hb (M + 1) _ fun Q hQ =>
            e ▸ valuation_shift_mul_deriv_le (ringChar k) h_loc_15996 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end square_corner_absolute_value_condition

theorem finsum_residues_eq_residue_trace {x : F} (hx : valuation_tuple_condition k x)
    [Mie_100 k k⟮x⟯] (w : k⟮x⟯) (hwK : valuation_tuple_condition k w) (h_loc_15996 : valuation_tuple_condition k (w : F)) (b : PadicComplexValuation k k⟮x⟯)
    (hb : b.valuation_pow_degree_le_of_total_degree_le w = 1) (h : F) :
    ∑ᶠ (Q : PadicComplexValuation k F) (_ : (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_residue_specialization Q = b),
      exists_surjective_residue_map_1 k (w : F) Q h = exists_surjective_residue_map_1 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finsum_fiber_eq_sum (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)) b fun Q => exists_surjective_residue_map_1 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset,
      Q.1 (h * rat_func_derivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).toFinset.sup
      fun Q => (-Q.valuation_pow_degree_le_of_total_degree_le (h * rat_func_derivation k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * rat_func_derivation k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.valuation_eq_exp_neg_valuation_exponent h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : PadicComplexValuation k F => (-Q.valuation_pow_degree_le_of_total_degree_le (h * rat_func_derivation k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.valuation_pow_degree_le_of_total_degree_le (h * rat_func_derivation k Q.u (w : F)))
    omega
  have := derivation_valuation_estimate hwK h_loc_15996 b hx hb M h fun Q hQ =>
    hM Q (((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials (IntermediateField.val k⟮x⟯)).exists_finite_field_parameters b).mem_toFinset.2 hQ)
  rwa [trace_residue_difference, sub_eq_zero] at this

end IntermediateFieldArithmetic
