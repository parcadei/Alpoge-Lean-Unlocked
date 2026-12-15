import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace univariate_specialization_condition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_subst_eq_nested_eval (c : γ → R) (x : polynomial_index_family s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = eval_nested_mv_polynomial c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (eval_nested_mv_polynomial c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → polynomial_index_family s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [eval_nested_mv_polynomial]) fun i => by
      rcases i with g | l
      · simp [eval_nested_mv_polynomial]
      · simp [hw l, exists_geometric_bound_of_generators, eval_nested_mv_polynomial]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_variable [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_aeval_sum_inr [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_variable c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end univariate_specialization_condition

open univariate_specialization_condition in
theorem univariate_specialization : univariate_specialization_condition := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_subst_eq_nested_eval c x z.x hx (𝓛.ρ i)
  · simp only [witt_constraint_polynomials, universal_bounded_polynomial, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_aeval_sum_inr, eval_subst_eq_nested_eval c x z.x hx]

end w_arith.FixedDegree_1
