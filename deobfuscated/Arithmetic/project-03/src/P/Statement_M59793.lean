import P.PolynomialComputability_M86714
import P.FgAdjoinAndIsTranscendenceBasis_M49544

namespace w_arith.Roth_1

def ridoutExplicit_1 (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem log_coefficient_norm_nonneg (f : Polynomial ℤ) : 0 ≤ Real.log (coefficientNorm_1 f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [coefficientNorm_1, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem ridout_mono {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutWith_1 C) :
    RidoutWith_1 C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := log_coefficient_norm_nonneg f
    have h₂ : 0 ≤ logSum_1 S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem ridout_degree_poly (d t : ℕ) : D.ExplicitConstantsForm_1.Poly (d + t) 30 (polynomial_degree_bound_three_params (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) + 1) := by
  have exh_100 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.ExplicitConstantsForm_1.Poly (d + t) 1 d := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsForm_1.Poly (d + t) 1 t := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsForm_1.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta polynomial_degree_bound_three_params degree_growth_bound_3 unary_polynomial_degree_bound
  apply D.ExplicitConstantsForm_1.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsForm_1.Poly.add | apply D.ExplicitConstantsForm_1.Poly.mul | apply D.ExplicitConstantsForm_1.Poly.fg_adjoin_and_is_transcendence_basis
        | apply D.ExplicitConstantsForm_1.Poly.pow | apply D.ExplicitConstantsForm_1.entire_function_condition.add | apply D.ExplicitConstantsForm_1.entire_function_condition.mul | apply D.ExplicitConstantsForm_1.entire_function_condition.fg_adjoin_and_is_transcendence_basis
        | apply D.ExplicitConstantsForm_1.entire_function_condition.pow | apply D.ExplicitConstantsForm_1.Poly.exists_polynomial_gl_curve_of_nilpotent
        | exact D.ExplicitConstantsForm_1.Poly.const 1 (by decide) | exact D.ExplicitConstantsForm_1.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsForm_1.Poly.const 5 (by decide)
  decide

theorem ridout_exponent_le (d t : ℕ) : 2 ^ (2 * (degree_growth_bound_3 (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (degree_growth_bound_3 (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : degree_growth_bound_3 (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold degree_growth_bound_3; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem ridout_rank_poly (d t : ℕ) : D.ExplicitConstantsForm_1.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (polynomial_rank_bound (2 * (degree_growth_bound_3 (d + 2) t - 1)) (polynomial_degree_bound_three_params (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t))) := by
  rw [D.ExplicitConstantsForm_1.Poly, polynomial_rank_bound]
  exact (((Nat.pow_le_pow_left (ridout_degree_poly d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (ridout_exponent_le d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem ridout_bound_le_explicit (d t : ℕ) : derived_uniform_bound (iterated_degree_bound_of_growth_function ArithmeticGrowth.recursive_complexity_bound) d t ≤ ridoutExplicit_1 d t := by
  have exh_100 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have h_le_2620 := ridout_rank_poly d t
  show D.ExplicitConstantsForm_1.entire_function_condition ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz h_le_2620 ⊢
  have hd : D.ExplicitConstantsForm_1.Poly z 1 d := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsForm_1.Poly z 1 t := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsForm_1.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsForm_1.Poly, pow_one]; omega
  delta derived_uniform_bound iterated_degree_bound_of_growth_function elimination_degree_bound auxiliary_degree_bound ArithmeticGrowth.recursive_complexity_bound level_elimination_degree_bound polynomial_elimination_degree_bound polynomial_degree_bound_of_dimension_and_order
  generalize polynomial_rank_bound (2 * (degree_growth_bound_3 (d + 2) t - 1)) (polynomial_degree_bound_three_params (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t)) = m at h_le_2620 ⊢
  delta polynomial_complexity_bound_5 polynomial_degree_bound_three_params level_degree_growth_bound degree_growth_bound_6 degree_growth_bound_3 unary_polynomial_degree_bound
  apply D.ExplicitConstantsForm_1.entire_function_condition.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsForm_1.Poly.add | apply D.ExplicitConstantsForm_1.Poly.mul | apply D.ExplicitConstantsForm_1.Poly.fg_adjoin_and_is_transcendence_basis
        | apply D.ExplicitConstantsForm_1.Poly.pow | apply D.ExplicitConstantsForm_1.entire_function_condition.add | apply D.ExplicitConstantsForm_1.entire_function_condition.mul | apply D.ExplicitConstantsForm_1.entire_function_condition.fg_adjoin_and_is_transcendence_basis
        | apply D.ExplicitConstantsForm_1.entire_function_condition.pow | apply D.ExplicitConstantsForm_1.Poly.exists_polynomial_gl_curve_of_nilpotent
        | exact D.ExplicitConstantsForm_1.Poly.const 1 (by decide) | exact D.ExplicitConstantsForm_1.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsForm_1.Poly.const 5 (by decide)
  decide

theorem Statement_1 : RidoutWith_1 ridoutExplicit_1 :=
  ridout_mono (fun d t _ => ridout_bound_le_explicit d t) (ridout_bounds_of_polynomial_bound ArithmeticGrowth.recursive_complexity_bound_spec).2.2.2.1

end w_arith.Roth_1
