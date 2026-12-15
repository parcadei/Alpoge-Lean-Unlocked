module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem mv_polynomial_elimination_condition_holds : mvpoly_elimination_condition := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (integer_witt_lift p (preserves_product_and_polynomial p) x i).coeff 0 = (x i : preserves_product_and_polynomial p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := preserves_product_and_polynomial p)) (x i)
  simp only [aeval_mem_and_val_eq, exists_map_of_aeval_eq_zero_iff, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : preserves_product_and_polynomial p)) = fun i => (integer_witt_lift p (preserves_product_and_polynomial p) x (commuting_span_involution_bound i 0).1.1).coeff (commuting_span_involution_bound i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end w_arith.Roth_1.NaturalScalarFamilyCondition
