import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators

open w_arith.IntermediateFieldIndependence_2

theorem local_contribution_of_polynomial_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (Q : Place_1 k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.finrank_le_sum_local_contributions 0 (v i)) (wed_100 : ∀ i, Q.finrank_le_sum_local_contributions m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.finrank_le_sum_local_contributions m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.to_add_valuation_1 k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.to_add_valuation_1 k F Q m _ _ ?_ ?_
    · simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hg (hreg i)
    · simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Q.constant_regular_at_place hL.field_algebra_condition _) (wed_100 i)

theorem local_bound_aeval {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (Q : Place_1 k F) (v : Fin 2 → F) (hreg : ∀ i, Q.finrank_le_sum_local_contributions 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.finrank_le_sum_local_contributions 0 (MvPolynomial.aeval v g) := by
  have h := local_contribution_of_polynomial_approximation hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.to_add_valuation_1 k F Q 0 _ _ h (Q.constant_regular_at_place hL.field_algebra_condition _)

noncomputable def binary_polynomial_as_iterated {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators
