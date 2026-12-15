import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.PolynomialLinearIndependence

open w_arith.Hyperbolic_1

inductive PolynomialVariable (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | h_arg_10201
  | action_on_indexed_lifts
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def polynomial_variable_assignment (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    PolynomialVariable n M → K
  | .frame a i => augmented_derivation_rows_1 x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .h_arg_10201 => ζ⁻¹
  | .action_on_indexed_lifts => v⁻¹

variable (k) in
def minor_polynomial (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (PolynomialVariable n M) k :=
  row_100 (fun a i => X (PolynomialVariable.frame a i)) α

def coordinate_relation_polynomial (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (PolynomialVariable n M) k :=
  conjugate_dual_list_criterion (fun i α => C (c i α)) (fun i => X (PolynomialVariable.frame 0 i)) fun a i => X (PolynomialVariable.frame a i)

variable (k) in
def one_cons_coordinate_variables : Fin (n + 1) → MvPolynomial (PolynomialVariable n M) k :=
  Fin.cons 1 fun j => X (PolynomialVariable.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aeval_minor_polynomial (w : PolynomialVariable n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (minor_polynomial k α) = row_100 (fun a i => w (PolynomialVariable.frame a i)) α := by
  simp only [minor_polynomial, row_100, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem frame_coordinate_relation (w : PolynomialVariable n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (coordinate_relation_polynomial c) =
      conjugate_dual_list_criterion (fun i α => algebraMap k A (c i α)) (fun i => w (PolynomialVariable.frame 0 i)) fun a i => w
          (PolynomialVariable.frame a i) := by
  simp only [coordinate_relation_polynomial, conjugate_dual_list_criterion, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show row_100 (fun a i => (X (PolynomialVariable.frame a i) : MvPolynomial (PolynomialVariable n M) k)) α = minor_polynomial k
      α from rfl,
    aeval_minor_polynomial]

theorem aeval_homogeneous_coordinate (w : PolynomialVariable n M → A) (i : Fin (n + 1)) :
    aeval w (one_cons_coordinate_variables k i) = (Fin.cons 1 fun j => w (PolynomialVariable.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [one_cons_coordinate_variables]

end w_arith.Hyperbolic_1.PolynomialLinearIndependence
