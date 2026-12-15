import P.EvalEqNestedEval_M41531
import P.HeightOneMulOfValuationLeOne_M16563

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.PolynomialLinearIndependence

open w_arith.Hyperbolic_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def witt_operator_eval (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    Space_1 n × ℂ) :
    ι → ℂ :=
  fun i => eval_at_generic_point p (S i) / eval_at_generic_point p (Polynomial.C Δ)

theorem exists_clear_denominators (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), eval_section_at_point ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : Space_1 n × ℂ, eval_at_generic_point p (Polynomial.C Δ) ≠ 0 →
        eval_at_generic_point p P = eval_at_generic_point p (Polynomial.C Δ) ^ d * aeval (witt_operator_eval Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [eval_section_at_point]
    · simp [eval_at_generic_point]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← polynomial_eval_eq_metric_eval] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, polynomial_eval_eq_metric_eval, eval_const_1]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← polynomial_eval_eq_metric_eval] at hP ⊢
      rw [map_mul, hP, polynomial_eval_eq_metric_eval, hS, map_mul, aeval_X]
      ring
    · have h : eval_at_generic_point p (S i) = eval_at_generic_point p (Polynomial.C Δ) * witt_operator_eval Δ S p i := by
        simp only [witt_operator_eval, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem exists_polynomial_clearing_denominators_2 (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : Space_1 n × ℂ, eval_at_generic_point p (Polynomial.C Δ) ≠ 0 →
        eval_at_generic_point p P = eval_at_generic_point p (Polynomial.C Δ) ^ d' * aeval (witt_operator_eval Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := exists_clear_denominators hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← polynomial_eval_eq_metric_eval] at hP ⊢
    rw [map_mul, map_pow, hP, polynomial_eval_eq_metric_eval, eval_const_1, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem eval_generic_constant_ne_zero {Z : SeparatingFormFamily n} (int_109 : invariant_specialization_condition ξ t Δ Z) {p : Space_1 n × ℂ} (hp : p ∈
    Z.homogeneous_system_of_integral_extension) :
    eval_at_generic_point p (Polynomial.C Δ) ≠ 0 := by
  rw [int_109.eval_constant_at_point]
  exact hp.2

theorem aeval_witt_operator_eq_zero {Z : SeparatingFormFamily n} (int_109 : invariant_specialization_condition ξ t Δ Z)
    (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension) : aeval (witt_operator_eval Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := exists_clear_denominators hS G
  have h0 := int_109.eval_generic_point_eq_zero (S := P) (by rw [polynomial_eval_eq_metric_eval, hP, hG, mul_zero]) hp
  rw [hP' p (eval_generic_constant_ne_zero int_109 hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (eval_generic_constant_ne_zero int_109 hp))

theorem sum_norm_sq_smul {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : exists_bounded_radical_certificate (fun j => c * v j) = ‖c‖ ^
    2 * exists_bounded_radical_certificate v := by
  simp [exists_bounded_radical_certificate, mul_pow, Finset.mul_sum]

theorem exists_lipschitz_remainder {Z : SeparatingFormFamily n} (int_109 : invariant_specialization_condition ξ t Δ Z) (hB : bombieri_lang_condition_7)
    (hS : ∀ i, eval_section_at_point ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : Dominates_1 k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖aeval (witt_operator_eval Δ S p) F‖ ^ 2 ≤ B * exists_bounded_radical_certificate fun j => aeval (witt_operator_eval Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := exists_polynomial_clearing_denominators_2 hS F
  choose d hG using fun j => exists_polynomial_clearing_denominators_2 hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : Dominates_1 k (fun j => eval_section_at_point ξ t (Q j)) (eval_section_at_point ξ t P) := by
    simp only [hP, hQ]
    exact hd.height_one_mul_of_valuation_le_one _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q int_109 hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := eval_generic_constant_ne_zero int_109 hp
  have h1 := hB' p hp
  simp only [← eval_eq_nested_eval_1, hP' p hΔ, hQ' _ p hΔ, sum_norm_sq_smul, norm_mul, mul_pow] at h1
  have hc : 0 < ‖eval_at_generic_point p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end w_arith.Hyperbolic_1.PolynomialLinearIndependence
