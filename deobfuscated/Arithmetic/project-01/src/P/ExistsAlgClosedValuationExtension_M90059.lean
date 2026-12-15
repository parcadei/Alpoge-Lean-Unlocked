import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace univariate_reduction_1

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev exists_alg_closed_valuation_extension : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ polynomial_index_family s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add_1 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul_1 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_nested_eval (c : γ → R) (x : polynomial_index_family s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (subst c P) =
      eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, eval_nested_mv_polynomial]
  | add p q hp hq => simp only [subst_add_1, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul_1, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, eval_nested_mv_polynomial, exists_geometric_bound_of_generators, exists_alg_closed_valuation_extension]

theorem eval_pderiv_subst (c : γ → R) (x : polynomial_index_family s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (pderiv (Sum.inr j) (subst c P)) =
      eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add_1, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (pderiv (Sum.inr j) (subst c (X v))) =
        eval_nested_mv_polynomial c x (rename exists_alg_closed_valuation_extension (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, eval_nested_mv_polynomial, exists_geometric_bound_of_generators, exists_alg_closed_valuation_extension, pderiv_X, Pi.single_apply]
    simp only [subst_mul_1, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_nested_eval]

end univariate_reduction_1

open univariate_reduction_1 in
theorem univariate_reduction_holds : univariate_reduction_1 := by
  intro s r φ R _ 𝓛 c x
  simp only [complement_jacobian, etale_jacobian_matrix]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact eval_pderiv_subst c x j (𝓛.ρ i)

end w_arith.FixedDegree_1
