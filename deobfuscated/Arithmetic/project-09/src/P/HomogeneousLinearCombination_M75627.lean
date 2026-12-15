import P.ReflectedPolynomialDerivationBound_M68923

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

namespace chart_change_identity

variable {F τ : Type} [Field F]

theorem eval_coset_polynomial {Λ : Set τ} (s : CosetPolynomialFamily F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (reflected_polynomial_derivation_bound s z y b a) = s.value_1 a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold reflected_polynomial_derivation_bound CosetPolynomialFamily.value_1
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem homogeneous_linear_combination_1 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, HomogeneousOppositeMap ρ z (y j)) (t : Fin q → F) : HomogeneousOppositeMap ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end chart_change_identity

open chart_change_identity in
theorem chart_change_formula : chart_change_identity := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, eval_coset_polynomial]
  exact hs.glue _ (homogeneous_linear_combination_1 ρ z y hy t) a b b'

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
