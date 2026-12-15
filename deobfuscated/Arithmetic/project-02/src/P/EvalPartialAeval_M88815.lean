import Mathlib

noncomputable section

open Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3

theorem exists_root_congr_of_derivative_unit {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have h_mem_1329 : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have h_loc_1568 : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp h_loc_1568 _)
  set exists_lift_of_jacobian_ne_zero : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with h_arg_5152
  have move : ∀ b, exists_lift_of_jacobian_ne_zero b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [h_arg_5152]; ring
  have intermediate_number_field_2 : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      exists_lift_of_jacobian_ne_zero b - b ∈ I ^ (n + 1) ∧ f.eval (exists_lift_of_jacobian_ne_zero b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have exists_square_parameter_configuration : exists_lift_of_jacobian_ne_zero b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨exists_square_parameter_configuration, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (exists_lift_of_jacobian_ne_zero b - b)
    have coefficient_linear_map_3 : f.eval b + f.derivative.eval b * (exists_lift_of_jacobian_ne_zero b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (h_mem_1329 b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, coefficient_linear_map_3, zero_add] at hr
    rw [hr]
    have hsq : (exists_lift_of_jacobian_ne_zero b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow exists_square_parameter_configuration 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => exists_lift_of_jacobian_ne_zero^[n] a₀ with hseq
  have h_loc_21454 : ∀ n, seq (n + 1) = exists_lift_of_jacobian_ne_zero (seq n) := fun n => Function.iterate_succ_apply' exists_lift_of_jacobian_ne_zero n a₀
  have absolute_value_extension_estimate : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨homogeneous_component_mem_move, com_102⟩ := intermediate_number_field_2 n (seq n) ih.1 ih.2
      rw [h_loc_21454]
      refine ⟨?_, com_102⟩
      have hsum : exists_lift_of_jacobian_ne_zero (seq n) - a₀ = (exists_lift_of_jacobian_ne_zero (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero homogeneous_component_mem_move) ih.1
  have h_loc_11068 : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have analytic_bound_half_ball : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, h_loc_11068]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k uniform_intermediate_valuation_condition_1 ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (exists_lift_of_jacobian_ne_zero (seq k) - seq k) := by
        rw [h_loc_21454]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (intermediate_number_field_2 k (seq k) (absolute_value_extension_estimate k).1 (absolute_value_extension_estimate k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq analytic_bound_half_ball
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, h_loc_11068] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, h_loc_11068]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have h_le_8549 : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [h_le_8549]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (absolute_value_extension_estimate n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (absolute_value_extension_estimate 1).1 (by simpa using close 1)

theorem derivative_aeval_single_variable {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) :
    derivative (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G) =
      MvPolynomial.aeval (fun j => if j = k then X else C (v j)) (MvPolynomial.pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : n = k
    · subst h
      simp
      ring
    · simp [h, mul_comm]

theorem eval_partial_aeval {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) (a : A) :
    (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G).eval a =
      MvPolynomial.aeval (Function.update v k a) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    by_cases h : n = k
    · subst h
      simp
    · simp [h]

theorem simple_root_coordinate_unique {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (wed_100 : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, eval_partial_aeval, eval_partial_aeval, ← hw', hw, Function.update_eq_self,
    wed_100, ← hf, derivative_aeval_single_variable, eval_partial_aeval, Function.update_eq_self, zero_add] at hc
  obtain ⟨u, hu'⟩ := hu
  have hunit : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hd) (↑u⁻¹ * c)
    have : MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k) =
        ↑u * ((w k - v k) * (↑u⁻¹ * c) + 1) := by
      rw [← hu']
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (↑u : A) (w k - v k), mul_assoc, ← mul_assoc (↑u : A),
        Units.mul_inv, one_mul]
      ring
    rw [this]
    exact u.isUnit.mul h1
  have house_zero_2 : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp house_zero_2).symm
  · rw [Function.update_of_ne h, hvw j h]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3
