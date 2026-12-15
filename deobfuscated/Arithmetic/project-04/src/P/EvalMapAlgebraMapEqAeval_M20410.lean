import P.ModelLiftingPrinciples_M91906

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.Log_1.PolynomialLinearIndependence

inductive PolynomialVariable (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | h_arg_10201
  | action_on_indexed_lifts
  | h_arg_11845
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def polynomial_variable_assignment (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : PolynomialVariable n M R → K
  | .frame a i => augmented_derivation_rows_1 x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .h_arg_10201 => ζ⁻¹
  | .action_on_indexed_lifts => v⁻¹
  | .h_arg_11845 => m⁻¹

def polynomial_variable_family (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (PolynomialVariable n M R) k :=
  Fin.cons (fun a => rename (PolynomialVariable.frame 0) (u a)) fun j a =>
    ∑ r, X (PolynomialVariable.lift j r) * rename (PolynomialVariable.frame 0) (θ r a)

variable (k) in
def one_cons_coordinate_variables : Fin (n + 1) → MvPolynomial (PolynomialVariable n M R) k :=
  Fin.cons 1 fun j => X (PolynomialVariable.coord j)

theorem derivation_coefficient_det_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (row_100 V α) = row_100 (fun a b => f (V a b)) α := by
  simp only [row_100, RingHom.map_det]
  congr 1

theorem map_conjugate_dual_expression {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (conjugate_dual_list_criterion l y V) = conjugate_dual_list_criterion (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [conjugate_dual_list_criterion, map_sum, map_mul, derivation_coefficient_det_map]

variable {A : Type} [CommRing A] [Algebra k A]

theorem coordinate_minor_expansion {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (row_100 V α) = row_100 (fun a b => aeval w (V a b)) α :=
  derivation_coefficient_det_map (aeval w).toRingHom V α

theorem aeval_conjugate_dual_list {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (conjugate_dual_list_criterion l y V) =
      conjugate_dual_list_criterion (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  map_conjugate_dual_expression (aeval w).toRingHom l y V

theorem aeval_frame_cons (w : PolynomialVariable n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (polynomial_variable_family θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [polynomial_variable_family, aeval_rename, Function.comp_def]
  | succ j => simp [polynomial_variable_family, aeval_rename, Function.comp_def]

theorem aeval_homogeneous_coordinate (w : PolynomialVariable n M R → A) (i : Fin (n + 1)) :
    aeval w (one_cons_coordinate_variables k i) = (Fin.cons 1 fun j => w (PolynomialVariable.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [one_cons_coordinate_variables]
  | succ j => simp [one_cons_coordinate_variables]

theorem eval_map_algebra_map_eq_aeval_1 [Algebra k ℂ] {N : ℕ} (y : Space_1 N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end w_arith.Hyperbolic_1.Log_1.PolynomialLinearIndependence
