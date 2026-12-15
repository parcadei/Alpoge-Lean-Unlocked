module
public import P.SmoothCoordinateFrame_M51921

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate

open MvPolynomial NumberField Height Module w_arith.quadratic_field_conjugate_height_bound w_arith.V.EffectiveForm_1

def smooth_frame_bounds : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded_1 s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (SmoothCoordinateFrame k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded_1 g (frame_difference_substitution (n := n) T E i)

def number_field_polynomial_family_hypothesis : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), polynomial_coordinate_family_condition T E ρ → ∃ v, Tangent_1 (frame_difference_substitution T E) (frame_evaluation T ρ x) v

def arithmetic_polynomial_size_bound : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : indexed_fiber k n T → SmoothCoordinateFrame k n T → L), polynomial_coordinate_family_condition T E ρ →
    Tangent_1 (frame_difference_substitution T E) (frame_evaluation T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      coordinate_minor (frame_evaluation T ρ x) v (frame_index_map T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - integral_family_over_fraction_field ρ (a i))⁻¹

def frame_polynomial_condition_1 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (frame_evaluation T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + projective_tuple_height ρ) + n * (k + 2) * finrank ℚ L

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate
