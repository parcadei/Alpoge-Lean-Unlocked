import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_arg_8017

variable {characteristic_locus : Type*} [Field characteristic_locus] [DecidableEq characteristic_locus]

def derivation_expansion_with_integral_remainder {W : WeierstrassCurve.Affine characteristic_locus} : W.Point → characteristic_locus
  | .zero => 0
  | .some _ y _ => y

variable (l : characteristic_locus) (C : AddSubgroup (MarkedLabel l).toAffine.Point)

def complex_vector_action : RatFunc characteristic_locus :=
  RatFunc.X + ∑ᶠ T ∈ marked_points l C,
    (algebraMap characteristic_locus (RatFunc characteristic_locus) ((derivative (f l)).eval (definable_exists_of_reindexing T)) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) +
      2 * algebraMap characteristic_locus (RatFunc characteristic_locus) ((f l).eval (definable_exists_of_reindexing T)) /
        (RatFunc.X - algebraMap characteristic_locus (RatFunc characteristic_locus) (definable_exists_of_reindexing T)) ^ 2)

def weighted_pair_height : RatFunc characteristic_locus :=
  (complex_vector_action l C + algebraMap characteristic_locus (RatFunc characteristic_locus) (exists_adjoin_generator_smul_sq l / 3)) / (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus)

def transform_nested_polynomial (ξ : RatFunc characteristic_locus) : RatFunc characteristic_locus :=
  2 * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) * rat_func_transform ξ -
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) * ξ

def recursive_weight_bound : characteristic_locus := l * ∏ᶠ T ∈ marked_points l C, l / definable_exists_of_reindexing T ^ 2

def characteristic_points : Fin 6 → characteristic_locus := ![1, l, a l, P l C, Q l C, R l C]

abbrev eval_eq_zero_of_aeval_eq_zero_of_indep (L : Type*) [Field L] [Algebra characteristic_locus L] [DecidableEq L] :
    (MarkedLabel l).toAffine.Point →+ ((MarkedLabel l).toAffine⁄L).Point :=
  Point.baseChange (W' := (MarkedLabel l).toAffine) characteristic_locus L

end h_arg_8017

def weierstrass_field_condition_9 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
    weighted_pair_height l C = RatFunc.X + algebraMap characteristic_locus (RatFunc characteristic_locus) (p l C) - M l (CompatibleLieEmbedding l C)

def weierstrass_height_condition_12 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra characteristic_locus L] [DecidableEq L] (S : ((MarkedLabel l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) →
        RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing S) (complex_vector_action l C) =
          definable_exists_of_reindexing S + ∑ᶠ T ∈ marked_points l C, (definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T) - algebraMap characteristic_locus L (definable_exists_of_reindexing T))

def elliptic_curve_arithmetic_condition : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra characteristic_locus L] [DecidableEq L] (S : ((MarkedLabel l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) →
        derivation_expansion_with_integral_remainder S * RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing S) (rat_func_transform (complex_vector_action l C)) =
          ∑ᶠ T ∈ (C : Set (MarkedLabel l).toAffine.Point), derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L T)

def weierstrass_number_field_condition_3 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra characteristic_locus L] [DecidableEq L] (S : ((MarkedLabel l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ eval_eq_zero_of_aeval_eq_zero_of_indep l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L U)) (complex_vector_action l C) =
            RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing S) (complex_vector_action l C) ∧
          derivation_expansion_with_integral_remainder (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L U) *
                   RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing (S + eval_eq_zero_of_aeval_eq_zero_of_indep l L U)) (rat_func_transform (complex_vector_action l C)) =
            derivation_expansion_with_integral_remainder S * RatFunc.eval (algebraMap characteristic_locus L) (definable_exists_of_reindexing S) (rat_func_transform (complex_vector_action l C))

def weierstrass_field_condition_3 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) * rat_func_transform (complex_vector_action l C) ^ 2 = aeval (complex_vector_action l C) (g l C)

def arithmetic_weierstrass_hypothesis : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) * rat_func_transform (weighted_pair_height l C) ^ 2 =
        (valuation_pow_degree_le_of_total_degree_le l C : RatFunc characteristic_locus) * aeval (weighted_pair_height l C) (weierstrass_polynomial l C)

def weierstrass_condition_6 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] (l : characteristic_locus) (ξ : RatFunc characteristic_locus),
    transform_nested_polynomial l ξ = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) * M l (ξ / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l))

def weierstrass_arithmetic_condition_20 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc characteristic_locus) (α β : characteristic_locus),
      M l z = algebraMap characteristic_locus (RatFunc characteristic_locus) α + algebraMap characteristic_locus (RatFunc characteristic_locus) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def weierstrass_arithmetic_condition_27 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (δ : Derivation ℤ characteristic_locus characteristic_locus), δ l = 1 →
      ∀ i : Fin 5, δ (has_deriv_at_matrix_subst l C i) = MvPolynomial.aeval (has_deriv_at_matrix_subst l C) (D ℤ (MvPolynomial.X i))

def polynomial_differential_condition_18 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] [Finite C'],
      valuation_pow_degree_le_of_total_degree_le l C = valuation_pow_degree_le_of_total_degree_le l C' → has_deriv_at_matrix_subst l C = has_deriv_at_matrix_subst l C' → C = C'

def polynomial_jacobian_condition_1 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (has_deriv_at_matrix_subst l C) (real_regularity_at ℤ) ≠ 0

def weierstrass_field_criterion : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C], Num_100 (has_deriv_at_matrix_subst l C)

def weierstrass_height_condition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      Height.logHeight (characteristic_points l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * affineHeight_1 l + 25 * Real.log (6 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ))

def affine_height_recursive_weight_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C], paired_compatibility_data l hl ∉ C →
      affineHeight_1 (recursive_weight_bound l C) ≤ 2 * affineHeight_1 l + 20 * Real.log (2 * (valuation_pow_degree_le_of_total_degree_le l C : ℝ))

end

end residue_matrix_condition_6.V
