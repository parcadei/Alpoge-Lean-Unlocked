module
public import P.CompareSectionsOfOrbitBounds_M61907

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def polynomial_condition_of_prime_lift (Q : (prime_poly_ring p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom prime_polynomial_eval)

def map_bivariate_prime_poly (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) : (prime_poly_ring p S)[X][Y] := Q.map (mapRingHom (map_cell_measure f))

def reduce_bivariate (Q : (prime_poly_ring p R)[X][Y]) : R[X][Y] :=
  residue_polynomial_value ((map_bivariate_prime_poly ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (witt_weight_bound_teichmuller (C X)) (witt_weight_bound_teichmuller Y))

theorem prime_lift_derivative (Q : (prime_poly_ring p R)[X][Y]) : polynomial_condition_of_prime_lift (derivative Q) = derivative (polynomial_condition_of_prime_lift Q) := by
  exact (derivative_map Q _).symm

theorem map_bivariate_derivative (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) :
    map_bivariate_prime_poly f (derivative Q) = derivative (map_bivariate_prime_poly f Q) := by
  exact (derivative_map Q _).symm

theorem monic_prime_lift {Q : (prime_poly_ring p R)[X][Y]} (hQ : Q.Monic) : (polynomial_condition_of_prime_lift Q).Monic := hQ.map _

theorem lift_bivariate_map (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) :
    polynomial_condition_of_prime_lift (map_bivariate_prime_poly f Q) = (polynomial_condition_of_prime_lift Q).map (mapRingHom f) := by
  simp only [polynomial_condition_of_prime_lift, map_bivariate_prime_poly, map_map, mapRingHom_comp, prime_poly_eval_comp_map]

theorem map_bivariate_prime_poly_comp {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) :
    map_bivariate_prime_poly g (map_bivariate_prime_poly f Q) = map_bivariate_prime_poly (g.comp f) Q := by
  simp only [map_bivariate_prime_poly, map_map, mapRingHom_comp, prime_poly_map_comp]

theorem map_bivariate_eval (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) (x y : prime_poly_ring p R) :
    map_cell_measure f (Q.evalEval x y) = (map_bivariate_prime_poly f Q).evalEval (map_cell_measure f x) (map_cell_measure f y) := by
  exact (map_mapRingHom_evalEval (map_cell_measure f) Q x y).symm

theorem map_bivariate_transform (f : R →+* S) (Q : (prime_poly_ring p R)[X][Y]) :
    reduce_bivariate (map_bivariate_prime_poly f Q) = (reduce_bivariate Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := map_bivariate_eval (p := p) (mapRingHom (mapRingHom f)) (map_bivariate_prime_poly ((C : R[X] →+* R[X][Y]).comp C) Q)
    (witt_weight_bound_teichmuller (C X)) (witt_weight_bound_teichmuller Y)
  simp only [map_teichmuller_1, coe_mapRingHom, map_C, map_X] at key
  rw [reduce_bivariate, reduce_bivariate, map_bivariate_prime_poly_comp, h, ← map_bivariate_prime_poly_comp, ← key, residue_value_map, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem aeval_aeval_eq_eval_eval (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem prime_eval_eval_eval (Q : (prime_poly_ring p R)[X][Y]) (x y : prime_poly_ring p S) :
    prime_polynomial_eval ((map_bivariate_prime_poly (algebraMap R S) Q).evalEval x y) =
      aevalAeval (prime_polynomial_eval x) (prime_polynomial_eval y) (polynomial_condition_of_prime_lift Q) := by
  rw [aeval_aeval_eq_eval_eval, ← lift_bivariate_map, polynomial_condition_of_prime_lift, map_mapRingHom_evalEval]

theorem witt_polynomial_eval_eval (Q : (prime_poly_ring p R)[X][Y]) (x y : S) :
    residue_polynomial_value ((map_bivariate_prime_poly (algebraMap R S) Q).evalEval (witt_weight_bound_teichmuller x) (witt_weight_bound_teichmuller y)) = aevalAeval x y (reduce_bivariate Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := map_bivariate_eval (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (map_bivariate_prime_poly ((C : R[X] →+* R[X][Y]).comp C) Q) (witt_weight_bound_teichmuller (C X)) (witt_weight_bound_teichmuller Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [map_teichmuller_1, map_teichmuller_1, hx, hy] at key
  rw [reduce_bivariate, ← h, ← map_bivariate_prime_poly_comp, ← key, residue_value_map]
  rfl

theorem residue_polynomial_eval_1 [CharP S p] (Q : (prime_poly_ring p R)[X][Y]) (x : S) (y : prime_poly_ring p S) :
    residue_polynomial_value ((map_bivariate_prime_poly (algebraMap R S) Q).evalEval (witt_weight_bound_teichmuller x) y) = aevalAeval x (prime_polynomial_eval y) (reduce_bivariate Q) +
      aevalAeval x (prime_polynomial_eval y) (derivative (polynomial_condition_of_prime_lift Q)) ^ p * residue_polynomial_value y := by
  conv_lhs => rw [← teichmuller_add_residue_eq y, ← map_evalRingHom_eval, eval_prime_const_add, residue_value_add_prime_poly_const,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← map_bivariate_derivative,
    witt_polynomial_eval_eval, prime_eval_eval_eval]
  simp only [prime_eval_teichmuller, prime_lift_derivative]

end w_arith.scalar_extension_condition_1
