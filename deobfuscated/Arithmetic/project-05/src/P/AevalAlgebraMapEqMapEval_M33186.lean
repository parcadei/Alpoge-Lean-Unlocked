module
public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

variable {F : Type} [Field F]

private theorem aeval_algebra_map_eq_map_eval_1 (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem HomogeneousBinaryMap.eq_zero_of_lift_eq_zero {δ : ℕ} (f : HomogeneousBinaryMap F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have house_zero_2 := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [aeval_algebra_map_eq_map_eval_1]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [HomogeneousBinaryMap.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun house_zero_2 e
  simpa using he

theorem polynomial_coordinate_condition_2 : polynomial_specialization_condition_5 := fun _ _ _ f x hx hlift => hx (f.eq_zero_of_lift_eq_zero x hlift)

end w_arith.uniform_boundedness_of_preperiodic_points
