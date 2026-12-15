module

public import P.EvalBivariateLinearMul_M56250

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldPolynomial_4

open Ari_102 com_125 com_125.Field MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldPolynomial_5
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem inv_upper_right_eq_neg (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem inv_lower_right_eq_top_left (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def exists_bounded_int_eval_ne_zero (E : h.IntegralUnimodularLifts k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.exists_factorial_unit_threshold_of_std v 0 1), algebraMap (𝓞 L) L (E.exists_factorial_unit_threshold_of_std v 0 0))

theorem first_row_entry (E : h.IntegralUnimodularLifts k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (antilinear_part_eq k 1)) :
    (toF (𝔽 := L) (transcendence_under_algebraic_extension E 1) * toF (𝔽 := L) (map_polynomial_family_comp E 1)) (v, i) m =
      eval_bivariate (exists_germ_action_hom E ^ ((antilinear_part_eq k 1 - 1 - m) / k) * X ^ (m : ℕ)) (antilinear_part_eq k 1 - 1) (exists_bounded_int_eval_ne_zero E v) := by
  have hk : antilinear_part_eq k 1 - 1 + 1 = antilinear_part_eq k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, eval_bivariate, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, transcendence_under_algebraic_extension, map_polynomial_family_comp, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, weighted_atlas_transform.matrix_row_polynomial, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [inv_upper_right_eq_neg _ (E.one v), inv_lower_right_eq_top_left _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [exists_bounded_int_eval_ne_zero, map_mul, map_pow, map_neg, hcoe]
  ring

theorem first_row_entry_of_lt (E : h.IntegralUnimodularLifts k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (antilinear_part_eq k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (transcendence_under_algebraic_extension E 1) * toF (𝔽 := L) (map_polynomial_family_comp E 1)) (v, i) m = 0 := by
  rw [first_row_entry E v i hi m]
  have hj : (antilinear_part_eq k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [antilinear_part_eq]; omega) (by simp only [antilinear_part_eq]; omega)
  have e : antilinear_part_eq k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (antilinear_part_eq k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, antilinear_part_eq]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ antilinear_part_eq k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [antilinear_part_eq]; omega)
  rw [hj, pow_one, e, show exists_germ_action_hom E = ∏ w, (C (E.exists_factorial_unit_threshold_of_std w 0 0) * X + C (E.exists_factorial_unit_threshold_of_std w 0 1)) from rfl,
    eval_bivariate_product _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [exists_bounded_int_eval_ne_zero, hcoe]
  ring

theorem high_coordinate_vanishes (E : h.IntegralUnimodularLifts k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (antilinear_part_eq k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (transcendence_under_algebraic_extension E 1) * toF (𝔽 := L) (map_polynomial_family_comp E 1)) (v, i) m =
      (exists_bounded_int_eval_ne_zero E v).1 ^ (m : ℕ) * (exists_bounded_int_eval_ne_zero E v).2 ^ (antilinear_part_eq k 1 - 1 - m) := by
  rw [first_row_entry E v i hi m]
  have h_lt_1267 := m.isLt
  have hj : (antilinear_part_eq k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [antilinear_part_eq] at *; omega)
  rw [hj, pow_zero, one_mul, eval_bivariate_monomial _ _ (by omega)]

theorem coordinate_power_expansion (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (x : Fin (antilinear_part_eq k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (antilinear_part_eq k 1), (if (m : ℕ) < k then (0 : L) else
      (exists_bounded_int_eval_ne_zero E v).1 ^ (m : ℕ) * (exists_bounded_int_eval_ne_zero E v).2 ^ (antilinear_part_eq k 1 - 1 - m)) • x m = 0)
    (m : Fin (antilinear_part_eq k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have h_lt_1267 : (m : ℕ) < 2 * k := by have := m.isLt; simpa [antilinear_part_eq] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.exists_factorial_unit_threshold_of_std v 0 1) ≠ 0 := by
    intro v wed_100
    apply h₀.2 v
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, toF, Matrix.map_apply, wed_100, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (exists_bounded_int_eval_ne_zero E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (exists_bounded_int_eval_ne_zero E v).2 / (exists_bounded_int_eval_ne_zero E v).1 := by
    intro v w hvw
    by_contra eva_108
    apply E.exists_uniform_weight_relation eva_108
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [exists_bounded_int_eval_ne_zero] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := antilinear_part_eq k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (antilinear_part_eq k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have wed_100 := congrArg φ (hx v)
      rw [map_sum, map_zero] at wed_100
      simp only [map_smul, smul_eq_mul] at wed_100
      have h_le_3292 : (exists_bounded_int_eval_ne_zero E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left h_le_3292
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) wed_100
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, antilinear_part_eq] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, antilinear_part_eq] at *; omega)
  have h_loc_16179 : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ eva_108
      rw [if_neg]
      intro heq
      apply eva_108
      ext
      have := m'.isLt
      simp only [hN, antilinear_part_eq] at *
      omega
    · simp
  rw [← h_loc_16179, hQ, coeff_zero]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldPolynomial_4
