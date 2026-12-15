module
public import P.NumberFieldPolynomialCondition_M26692
public import P.EffectiveFormBoundMono_M12909

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses System
open Fintype (card)

namespace leading_coordinate_height_bound

open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.has_local_solution

theorem quadratic_add_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((four_mul_succ_sq_le_window (n + d)).trans (hG.2 (n + d)))

theorem double_iterate_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (quadratic_add_le_prime_power_window hG.1 n d))).trans (triple_apply_le_iterate hG _)

theorem scaled_reciprocal_le {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end leading_coordinate_height_bound

open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.has_local_solution leading_coordinate_height_bound in
theorem number_field_polynomial_estimate_45 : number_field_polynomial_condition_226 := by
  intro euler G G' hG quot exists_finsupp_finite_place_exponents exists_homogeneous_substitution S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have h_le_796 : card (S.IndependentTriple lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injective_coordinate_index).trans hn
  have hsize : card (S.IndependentTriple lead ⊕ S.ν) + card (PolynomialVariable S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (PolynomialVariable S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [PolynomialVariable, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_7 : ∀ i, Bounded_1 (4 * (n + 1) ^ 2 + d) (auxiliary_variable_map lead i) := fun i => by
    have h0 := bounded_of_card_and_pow_le (hρ i) hn
    have h1 := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (exists_nonzero_integer_specialization lead) h0
      (specialization_bounded_by_one lead)
    exact effective_form_bound_mono h1 (by nlinarith)
  have hentry : ∀ k, Bounded_1 (4 * (n + 1) ^ 2 + d) (independent_variable_polynomial lead x k) ∧
      Bounded_1 (4 * (n + 1) ^ 2 + d) (independent_variable_polynomial_1 lead x k) := fun k => by
    have hc : Bounded_1 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ) := bounded_int_const (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      exact ⟨effective_form_bound_mono hc (by omega), effective_form_bound_mono (bounded_int_const (c := 1) (by norm_num)) (by omega)⟩
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      have hm := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (specialization_bounded_by_one lead k.2.1)
      have ha := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (specialization_bounded_by_one lead k.1) hm
      exact ⟨effective_form_bound_mono ha (by omega), effective_form_bound_mono (specialization_bounded_by_one lead k.2.1) (by omega)⟩
  have exists_weighted_homogeneous_monic_relation : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, mat_106⟩ := exists_finsupp_finite_place_exponents S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.IndependentTriple lead) S.ν (PolynomialVariable S) (auxiliary_variable_map lead) (independent_variable_polynomial lead x)
      (independent_variable_polynomial_1 lead x) hsize h_diff_7 hentry F exists_weighted_homogeneous_monic_relation (x ∘ exists_realization_with_prescribed_basis lead) (fun s m => v s.1 (exists_realization_with_prescribed_basis lead m))
      (eval_polynomial_variable x) (triple_variable_value x v) (variable_reindex_compatibility hyp hnx) (leading_coordinate_eval hnx) (independent_variable_expansion hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (prime_power_window_bounds_1 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := exists_homogeneous_substitution S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (double_iterate_le_lift hG n d), fun α => (hs.2.2 α).trans (double_iterate_le_lift hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) ha hb
    have heq : w_arith.V.adelic_height (coordinate_minor (eval_polynomial_variable x) (triple_variable_value x v)) (fun I s => eval_polynomial_variable x (I s))
        (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) =
        w_arith.V.adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, fib_104 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ exists_realization_with_prescribed_basis lead) l) ≤ n * ∑ b, fib_104 S.β x b := by
      calc _ ≤ ∑ _l : S.IndependentTriple lead ⊕ S.ν, ∑ b, fib_104 S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_le_sum euler hl hyp hnx _
        _ = card (S.IndependentTriple lead ⊕ S.ν) * ∑ b, fib_104 S.β x b := by simp
        _ ≤ n * ∑ b, fib_104 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_796) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have h_loc_19293 := scaled_reciprocal_le (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast pol_103 hG hn d
    simp only [w_arith.V.number_field_polynomial_relation_1.rhs]
    push_cast at hf hmono h_loc_19293 ⊢
    linarith

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
