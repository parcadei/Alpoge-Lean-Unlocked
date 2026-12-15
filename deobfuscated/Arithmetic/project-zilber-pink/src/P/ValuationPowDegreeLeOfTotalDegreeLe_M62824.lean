import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6

open Polynomial WeierstrassCurve.Affine

noncomputable section

section FixedPairDecomposition

variable {characteristic_locus : Type*} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus]

def f (l : characteristic_locus) : characteristic_locus[X] := X * (X - 1) * (X - Polynomial.C l)

def exists_adjoin_generator_smul_sq (l : characteristic_locus) : characteristic_locus := -(1 + l)

def MarkedLabel (l : characteristic_locus) : WeierstrassCurve characteristic_locus := { a₁ := 0, a₂ := exists_adjoin_generator_smul_sq l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero characteristic_locus] [DecidableEq characteristic_locus] in
theorem origin_nonsingular {l : characteristic_locus} (hl : l ≠ 0) : (MarkedLabel l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, MarkedLabel], Or.inl ?_⟩
  simpa [MarkedLabel] using hl

def paired_compatibility_data (l : characteristic_locus) (hl : l ≠ 0) : (MarkedLabel l).toAffine.Point := .some 0 0 (origin_nonsingular hl)

def definable_exists_of_reindexing {W : WeierstrassCurve.Affine characteristic_locus} : W.Point → characteristic_locus
  | .zero => 0
  | .some x _ _ => x

variable (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point)

abbrev marked_points : Set (MarkedLabel l).toAffine.Point := (C : Set (MarkedLabel l).toAffine.Point) \ {0}

def valuation_pow_degree_le_of_total_degree_le : ℕ := Nat.card C

def variable_degree_and_coeff_le : characteristic_locus := ∑ᶠ T ∈ marked_points l C, definable_exists_of_reindexing T

def sf : characteristic_locus := ∑ᶠ T ∈ marked_points l C, (f l).eval (definable_exists_of_reindexing T)

def polynomial_ideal_point_set_condition : characteristic_locus[X] := ∏ᶠ T ∈ marked_points l C, (X - Polynomial.C (definable_exists_of_reindexing T))

def rat_func_transform (z : RatFunc characteristic_locus) : RatFunc characteristic_locus :=
  algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom) ^ 2

def CompatibleLieEmbedding : RatFunc characteristic_locus :=
  algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (polynomial_ideal_point_set_condition l C)) /
    ((valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (polynomial_ideal_point_set_condition l C))

def M (z : RatFunc characteristic_locus) : RatFunc characteristic_locus :=
  algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) * z +
    2 * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) * rat_func_transform z

def affine_height_le_of_pullback_vanishes : characteristic_locus := ∑ᶠ T ∈ marked_points l C, (derivative (f l)).eval (definable_exists_of_reindexing T)

def homogeneous_quotient_span_eq_iff : characteristic_locus :=
  ∑ᶠ T ∈ marked_points l C, (2 * (f l).eval (definable_exists_of_reindexing T) + definable_exists_of_reindexing T * (derivative (f l)).eval (definable_exists_of_reindexing T))

def g : characteristic_locus[X] :=
  X ^ 3 + Polynomial.C (exists_adjoin_generator_smul_sq l) * X ^ 2 + Polynomial.C (l - 5 * affine_height_le_of_pullback_vanishes l C) * X +
    Polynomial.C (-4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C - 7 * homogeneous_quotient_span_eq_iff l C)

def weierstrass_polynomial : characteristic_locus[X] :=
  (g l C).comp (Polynomial.C (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * X - Polynomial.C (exists_adjoin_generator_smul_sq l / 3)) *
    Polynomial.C (1 / (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 3)

def Q : characteristic_locus := (exists_adjoin_generator_smul_sq l ^ 2 - 3 * (l - 5 * affine_height_le_of_pullback_vanishes l C)) / (9 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 2)

def R : characteristic_locus :=
  (2 * exists_adjoin_generator_smul_sq l ^ 3 / 27 - exists_adjoin_generator_smul_sq l * (l - 5 * affine_height_le_of_pullback_vanishes l C) / 3 + (-4 * exists_adjoin_generator_smul_sq l * affine_height_le_of_pullback_vanishes l C - 7 * homogeneous_quotient_span_eq_iff l C)) /
    (2 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ^ 3)

def p : characteristic_locus := (exists_adjoin_generator_smul_sq l / 3 - variable_degree_and_coeff_le l C) / (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus)

def P : characteristic_locus := p l C + l

def a : characteristic_locus := 1 / (2 * l * (l - 1))

def has_deriv_at_matrix_subst : Fin 5 → characteristic_locus := ![l, a l, P l C, Q l C, R l C]

theorem weierstrass_cubic_eq (hn : (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) ≠ 0) :
    weierstrass_polynomial l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite characteristic_locus := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [weierstrass_polynomial, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero characteristic_locus] [DecidableEq characteristic_locus] in
theorem derivative_algebra_map_poly (q : characteristic_locus[X]) :
    rat_func_transform (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) q) = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative q) := by
  simp [rat_func_transform, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end FixedPairDecomposition

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev analytic_parameter_space_1 : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := analytic_parameter_space_1 ℤ

def weierstrass_coordinates : analytic_parameter_space_1 k := X 0
def weierstrass_index_1 : analytic_parameter_space_1 k := X 1
def weierstrass_aux_coordinates : analytic_parameter_space_1 k := X 2
def weierstrass_coordinates_1 : analytic_parameter_space_1 k := X 3
def weierstrass_index_2 : analytic_parameter_space_1 k := X 4

def e : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k) :=
  (weierstrass_aux_coordinates k ^ 2 - weierstrass_coordinates_1 k) • pderiv 2 + (4 * (weierstrass_aux_coordinates k * weierstrass_coordinates_1 k - weierstrass_index_2 k)) • pderiv 3 +
    (6 * (weierstrass_aux_coordinates k * weierstrass_index_2 k - weierstrass_coordinates_1 k ^ 2)) • pderiv 4

def h : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k) :=
  (2 * weierstrass_aux_coordinates k) • pderiv 2 + (4 * weierstrass_coordinates_1 k) • pderiv 3 + (6 * weierstrass_index_2 k) • pderiv 4

def admissible_weight_valuation_bound_1 : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k) := pderiv 2

def weierstrass_coordinate_data : analytic_parameter_space_1 k := weierstrass_index_1 k * weierstrass_coordinates k * (weierstrass_coordinates k - 1)

def D : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k) :=
  pderiv 0 - (2 * weierstrass_index_1 k ^ 2 * (2 * weierstrass_coordinates k - 1)) • pderiv 1 + weierstrass_index_1 k • e k + weierstrass_coordinate_data k • admissible_weight_valuation_bound_1 k

def tendsto_inv_pow_at_top_zero : analytic_parameter_space_1 k := 2 * weierstrass_coordinates k * (weierstrass_coordinates k - 1) * weierstrass_index_1 k - 1

def real_regularity_at : analytic_parameter_space_1 k := weierstrass_coordinates_1 k ^ 3 - weierstrass_index_2 k ^ 2

def Num_100 {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (tendsto_inv_pow_at_top_zero ℤ) = 0 ∧ aeval y (real_regularity_at ℤ) ≠ 0

theorem weierstrass_coordinate_deriv_eq_one : D k (weierstrass_coordinates k) = 1 := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem derivative_weierstrass_index : D k (weierstrass_index_1 k) = -(2 * weierstrass_index_1 k ^ 2 * (2 * weierstrass_coordinates k - 1)) := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem derivation_polynomial_of_coordinate_one : D k (weierstrass_aux_coordinates k) = weierstrass_index_1 k * (weierstrass_aux_coordinates k ^ 2 - weierstrass_coordinates_1 k) + weierstrass_coordinate_data k := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem deriv_weierstrass_coordinate : D k (weierstrass_coordinates_1 k) = weierstrass_index_1 k * (4 * (weierstrass_aux_coordinates k * weierstrass_coordinates_1 k - weierstrass_index_2 k)) := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

theorem deriv_weierstrass_index : D k (weierstrass_index_2 k) = weierstrass_index_1 k * (6 * (weierstrass_aux_coordinates k * weierstrass_index_2 k - weierstrass_coordinates_1 k ^ 2)) := by
  simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, pderiv_X]

end Ring

end

end residue_matrix_condition_6
