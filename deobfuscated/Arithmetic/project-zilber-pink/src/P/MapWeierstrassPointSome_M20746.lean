import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.C.WeierstrassPolynomial_2

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {singleton_height_bound_iff : WeierstrassCurve.Affine F} {polynomial_differentiation_condition_1 : WeierstrassCurve.Affine K}

def map_weierstrass_point (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, singleton_height_bound_iff.Nonsingular x y → polynomial_differentiation_condition_1.Nonsingular (X x) (Y x y)) : singleton_height_bound_iff.Point → polynomial_differentiation_condition_1.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (exists_bezout_on_zero_locus x y h)

theorem map_weierstrass_point_zero (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, singleton_height_bound_iff.Nonsingular x y → polynomial_differentiation_condition_1.Nonsingular (X x) (Y x y)) :
    map_weierstrass_point X Y exists_bezout_on_zero_locus 0 = 0 := rfl

theorem map_weierstrass_point_some (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, singleton_height_bound_iff.Nonsingular x y → polynomial_differentiation_condition_1.Nonsingular (X x) (Y x y)) (x y : F)
    (h : singleton_height_bound_iff.Nonsingular x y) : map_weierstrass_point X Y exists_bezout_on_zero_locus (.some x y h) = .some (X x) (Y x y) (exists_bezout_on_zero_locus x y h) := rfl

theorem map_weierstrass_point_neg [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (exists_bezout_on_zero_locus : ∀ x y, singleton_height_bound_iff.Nonsingular x y → polynomial_differentiation_condition_1.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (singleton_height_bound_iff.negY x y) = polynomial_differentiation_condition_1.negY (X x) (Y x y))
    (h_loc_22959 : Function.Injective X) (h_loc_10799 : ∀ x, Function.Injective (Y x))
    (h_le_7000 : ∀ x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2, singleton_height_bound_iff.Equation x1 mixed_anticommutator_eq_scaled_delta → singleton_height_bound_iff.Equation deformed_anticommutator y2 →
      ¬(x1 = deformed_anticommutator ∧ mixed_anticommutator_eq_scaled_delta = singleton_height_bound_iff.negY deformed_anticommutator y2) →
      polynomial_differentiation_condition_1.slope (X x1) (X deformed_anticommutator) (Y x1 mixed_anticommutator_eq_scaled_delta) (Y deformed_anticommutator y2) = L (singleton_height_bound_iff.slope x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2))
    (h_loc_14672 : ∀ x1 deformed_anticommutator l, X (singleton_height_bound_iff.addX x1 deformed_anticommutator l) = polynomial_differentiation_condition_1.addX (X x1) (X deformed_anticommutator) (L l))
    (h_loc_21838 : ∀ x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta l,
      Y (singleton_height_bound_iff.addX x1 deformed_anticommutator l) (singleton_height_bound_iff.addY x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta l) = polynomial_differentiation_condition_1.addY (X x1) (X deformed_anticommutator) (Y x1 mixed_anticommutator_eq_scaled_delta) (L l))
    (P Q : singleton_height_bound_iff.Point) : map_weierstrass_point X Y exists_bezout_on_zero_locus (P + Q) = map_weierstrass_point X Y exists_bezout_on_zero_locus P + map_weierstrass_point X Y exists_bezout_on_zero_locus Q := by
  rcases P with _ | ⟨x1, mixed_anticommutator_eq_scaled_delta, h1⟩ <;> rcases Q with _ | ⟨deformed_anticommutator, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = deformed_anticommutator ∧ mixed_anticommutator_eq_scaled_delta = singleton_height_bound_iff.negY deformed_anticommutator y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, map_weierstrass_point_some, map_weierstrass_point_some,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X deformed_anticommutator ∧ Y x1 mixed_anticommutator_eq_scaled_delta = polynomial_differentiation_condition_1.negY (X deformed_anticommutator) (Y deformed_anticommutator y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := h_loc_22959 hx
        subst hx'
        exact hxy ⟨rfl, h_loc_10799 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, map_weierstrass_point_some, map_weierstrass_point_some, map_weierstrass_point_some, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [h_le_7000 x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 h1.1 h2.1 hxy, h_loc_14672, h_loc_21838]
      exact ⟨rfl, rfl⟩

theorem map_weierstrass_point_injective (X : F → K) (Y : F → F → K)
    (exists_bezout_on_zero_locus : ∀ x y, singleton_height_bound_iff.Nonsingular x y → polynomial_differentiation_condition_1.Nonsingular (X x) (Y x y))
    (h_loc_22959 : Function.Injective X) (h_loc_10799 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (map_weierstrass_point X Y exists_bezout_on_zero_locus) := by
  rintro (_ | ⟨x1, mixed_anticommutator_eq_scaled_delta, h1⟩) (_ | ⟨deformed_anticommutator, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [map_weierstrass_point_some, Point.some.injEq] at h
    have hx := h_loc_22959 h.1
    subst hx
    have hy := h_loc_10799 x1 h.2
    subst hy
    rfl

end residue_matrix_condition_6.C.WeierstrassPolynomial_2
