module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

private theorem eval_eval_eq_eval_ring_hom (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem polynomial_matrix_ring_spec : eval_eval_shift := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, eval_eval_eq_eval_ring_hom, eval_eval_eq_eval_ring_hom, eval_C, eval₂_map, hφ, eval_C]

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
