module
public import P.QuadraticGrowthSequence_M16508

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate

open MvPolynomial NumberField w_arith.quadratic_field_conjugate_height_bound

abbrev indexed_fiber (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev indexed_face_family (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev SmoothCoordinateFrame (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := indexed_fiber k n T ⊕ indexed_face_family k n T

def smooth_coordinate_frame {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : SmoothCoordinateFrame k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def smooth_frame_polynomial {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (SmoothCoordinateFrame k n T) ℤ :=
  Fin.cases 0 (fun j => X (smooth_coordinate_frame n T j)) a

def frame_difference_substitution {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    indexed_face_family k n T → MvPolynomial (SmoothCoordinateFrame k n T) ℤ
  | .inl b => rename (smooth_coordinate_frame n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + smooth_frame_polynomial n T p.2

def frame_evaluation {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : SmoothCoordinateFrame k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - integral_family_over_fraction_field ρ p.2

def frame_index_map {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : indexed_fiber k n T → SmoothCoordinateFrame k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def finite_place_coordinate_weight {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : indexed_fiber k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate
