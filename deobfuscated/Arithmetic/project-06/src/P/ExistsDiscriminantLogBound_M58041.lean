import P.IterateUpperBound_M49271
import P.EffectiveFormBoundMono_M12909

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.ValuationIntegralityCriterion System
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.has_local_solution
open Fintype (card)

namespace local_solution_of_lift_and_polynomial_data

theorem exists_discriminant_log_bound (hT : dedekind_factorial_bound_context_condition) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * recursive_complexity_bound (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * recursive_complexity_bound (G' n) F := by
  obtain ⟨-, hmono, has_independent_restrictions, -, hmul⟩ := hT F
  have h_loc_19305 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ recursive_complexity_bound (G (4 * (n + 1) ^ 2)) F :=
    (has_independent_restrictions _).trans (hmono _ _ (hG.1.1 h_loc_19305))
  have h2 : ((2 : ℕ) : ℝ) * recursive_complexity_bound (G (4 * (n + 1) ^ 2)) F ≤ recursive_complexity_bound (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (add_le_prime_window hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := auxiliary_index_card_le hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have abv_100 := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end local_solution_of_lift_and_polynomial_data

open local_solution_of_lift_and_polynomial_data in
theorem arithmetic_polynomial_bound_holds_6 : local_solution_of_lift_and_polynomial_data := by
  intro hT euler G G' hG quot exists_finsupp_finite_place_exponents exists_homogeneous_substitution S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_le_796 : card (S.IndependentTriple lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injective_coordinate_index).trans hn
  have hsize : card (S.IndependentTriple lead ⊕ S.ν) + card (PolynomialVariable S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (PolynomialVariable S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [PolynomialVariable, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_7 : ∀ i, Bounded_1 (4 * (n + 1) ^ 2) (auxiliary_variable_map lead i) := fun i => by
    have h0 := bounded_of_card_and_pow_le (hρ i) hn
    have h1 := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (exists_nonzero_integer_specialization lead) h0
      (specialization_bounded_by_one lead)
    exact effective_form_bound_mono h1 (by nlinarith)
  have hentry : ∀ k, Bounded_1 (4 * (n + 1) ^ 2) (independent_variable_polynomial lead x k) ∧
      Bounded_1 (4 * (n + 1) ^ 2) (independent_variable_polynomial_1 lead x k) := fun k => by
    have hc : Bounded_1 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.IndependentTriple lead ⊕ S.ν) ℤ) := bounded_int_const (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      exact ⟨effective_form_bound_mono hc (by omega), effective_form_bound_mono (bounded_int_const (c := 1) (by norm_num)) (by omega)⟩
    · simp only [independent_variable_polynomial, independent_variable_polynomial_1, h, ↓reduceIte]
      have hm := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (specialization_bounded_by_one lead k.2.1)
      have ha := (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_growth_principle_1 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (specialization_bounded_by_one lead k.1) hm
      exact ⟨effective_form_bound_mono ha (by omega), effective_form_bound_mono (specialization_bounded_by_one lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, mat_106⟩ := exists_finsupp_finite_place_exponents S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.IndependentTriple lead) S.ν (PolynomialVariable S) (auxiliary_variable_map lead) (independent_variable_polynomial lead x) (independent_variable_polynomial_1 lead x)
      hsize h_diff_7 hentry F (x ∘ exists_realization_with_prescribed_basis lead) (fun s m => v s.1 (exists_realization_with_prescribed_basis lead m)) (eval_polynomial_variable x) (triple_variable_value x v)
      (variable_reindex_compatibility hyp hnx) (leading_coordinate_eval hnx) (independent_variable_expansion hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (prime_power_window_bounds_1 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := exists_homogeneous_substitution S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (auxiliary_index_card_le hG n), fun α => (hs.2.2 α).trans (auxiliary_index_card_le hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) ha hb
    have heq : adelic_height (coordinate_minor (eval_polynomial_variable x) (triple_variable_value x v)) (fun I s => eval_polynomial_variable x (I s))
        (fun w => frame_triple_variable lead (a w)) (fun w => frame_triple_variable lead (b w)) =
        adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b :=
      rfl
    rw [heq] at hf
    have adj_101 : 0 ≤ ∑ b, fib_104 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ exists_realization_with_prescribed_basis lead) l) ≤ n * ∑ b, fib_104 S.β x b := by
      calc _ ≤ ∑ _l : S.IndependentTriple lead ⊕ S.ν, ∑ b, fib_104 S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_le_sum euler hl hyp hnx _
        _ = card (S.IndependentTriple lead ⊕ S.ν) * ∑ b, fib_104 S.β x b := by simp
        _ ≤ n * ∑ b, fib_104 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_796) adj_101
    have h_loc_19293 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, fib_104 S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, fib_104 S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hlo_101 := exists_discriminant_log_bound hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
