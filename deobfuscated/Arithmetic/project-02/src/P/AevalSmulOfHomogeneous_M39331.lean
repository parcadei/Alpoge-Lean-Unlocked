import P.ExistsChartForParameterFiber_M53953

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem weight_add_eq_of_small_perturbation (x u : σ → F) (p q : MvPolynomial σ ℤ) : differentiable_on_fderiv_apply x u (p + q) = differentiable_on_fderiv_apply x u p + differentiable_on_fderiv_apply x u q := by
  simp only [differentiable_on_fderiv_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem directional_deriv_sub (x u : σ → F) (p q : MvPolynomial σ ℤ) : differentiable_on_fderiv_apply x u (p - q) = differentiable_on_fderiv_apply x u p - differentiable_on_fderiv_apply x u q := by
  simp only [differentiable_on_fderiv_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem polynomial_directional_derivative_mul (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    differentiable_on_fderiv_apply x u (p * q) = differentiable_on_fderiv_apply x u p * aeval x q + aeval x p * differentiable_on_fderiv_apply x u q := by
  unfold differentiable_on_fderiv_apply
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem directional_derivative_constant (x u : σ → F) (c : ℤ) : differentiable_on_fderiv_apply x u (C c) = 0 := by
  simp only [differentiable_on_fderiv_apply, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem differentiable_on_fderiv_apply_X (x u : σ → F) (l : σ) : differentiable_on_fderiv_apply x u (X l) = u l := by
  unfold differentiable_on_fderiv_apply
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem directional_derivative_coordinate_power (x u : σ → F) (b : σ) (e : ℕ) : differentiable_on_fderiv_apply x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, directional_derivative_constant]; simp
  | succ e ih =>
    rw [pow_succ, polynomial_directional_derivative_mul, map_pow, aeval_X, differentiable_on_fderiv_apply_X]
    push_cast
    linear_combination x b * ih

theorem directional_deriv_aeval [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    differentiable_on_fderiv_apply x u (bind₁ φ P) = differentiable_on_fderiv_apply (fun a => aeval x (φ a)) (fun a => differentiable_on_fderiv_apply x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, directional_derivative_constant, directional_derivative_constant]
  next p q hp hq => rw [map_add, weight_add_eq_of_small_perturbation, weight_add_eq_of_small_perturbation, hp, hq]
  next p n hp => rw [map_mul, polynomial_directional_derivative_mul, polynomial_directional_derivative_mul, hp, bind₁_X_right, differentiable_on_fderiv_apply_X, aeval_bind₁, aeval_X]

theorem aeval_smul_of_homogeneous_3 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem directional_deriv_smul_of_homogeneous {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    differentiable_on_fderiv_apply (c • z) (c • u) r = c ^ m * differentiable_on_fderiv_apply z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, directional_derivative_constant, directional_derivative_constant, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold differentiable_on_fderiv_apply
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [aeval_smul_of_homogeneous_3 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end w_arith.ExtensionMatrices.PolynomialHeight
