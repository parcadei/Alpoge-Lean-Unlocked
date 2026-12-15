import P.ExistsSIntegerToValuationSubring_M63483

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialDegree_2
open MvPolynomial w_arith.V
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [CommRing k]

theorem eval_nested_clear_denominators {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [eval_nested_mv_polynomial, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_aeval_int {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderiv_aeval_of_delta {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section affine_ratio_cover_point_coordinates
variable {γ ι : Type} [Fintype ι]

def eval_with_direction (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, eval_nested_mv_polynomial c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem eval_with_direction_sub (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_with_direction c x w (P - Q) = eval_with_direction c x w P - eval_with_direction c x w Q := by
  simp [eval_with_direction, sub_mul, Finset.sum_sub_distrib]

theorem directional_eval_one_2 : eval_with_direction c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [eval_with_direction]

theorem directional_eval_left_variable (g : γ) : eval_with_direction c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [eval_with_direction, pderiv_X]

theorem directional_eval_rename_right [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    eval_with_direction c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, eval_nested_clear_denominators, aeval_rename]
  rfl

theorem directional_eval_chain_rule {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    eval_with_direction c x w (aeval Φ P) = ∑ m, aeval (fun n => eval_nested_mv_polynomial c x (Φ n)) (pderiv m P) * eval_with_direction c x w (Φ m) := by
  simp only [eval_with_direction, pderiv_aeval_of_delta, map_sum, map_mul, eval_nested_clear_denominators, aeval_aeval_int, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end affine_ratio_cover_point_coordinates

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aeval_substitution (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = eval_nested_mv_polynomial c x P := by
  rw [subst, eval_nested_clear_denominators]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderiv_aeval_sum_inr [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end w_arith.RelativeForm_1.PolynomialDegree_2
