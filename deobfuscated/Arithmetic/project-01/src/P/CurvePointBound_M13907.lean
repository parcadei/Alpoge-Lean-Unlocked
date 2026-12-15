import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ExistsIntegralAdjointSeparator_M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def weierstrass_arithmetic_condition_12 : Prop :=
  ∀ (characteristic_locus h_arg_11088 : Type) [Field characteristic_locus] [Field h_arg_11088] [CharZero characteristic_locus] [DecidableEq characteristic_locus] [DecidableEq h_arg_11088]
    (φ : characteristic_locus →+* h_arg_11088) (l : characteristic_locus),
    ∃ m : (MarkedLabel l).toAffine.Point →+ (MarkedLabel (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : characteristic_locus) (h : (MarkedLabel l).toAffine.Nonsingular x y),
        ∃ h' : (MarkedLabel (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def weierstrass_height_condition_23 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def frame_map_additive_and_bijective : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : WittCoordinateLift W, fr.field_range_le_of_ratios_generate (P + Q) = fr.field_range_le_of_ratios_generate P + fr.field_range_le_of_ratios_generate Q) ∧ Function.Bijective fr.field_range_le_of_ratios_generate

def weierstrass_discriminant_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : WittCoordinateLift W,
      definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate (exists_independent_descent W σ P)) = σ (definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate P)) ∧
        F.derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate (exists_independent_descent W σ P)) = σ fr.s / fr.s * σ (F.derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate P))

def weierstrass_conductor_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (MarkedLabel fr.lam).c₄ ^ 3 / (MarkedLabel fr.lam).Δ

def marked_curve_add_sub_product_and_sum : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ S T : (MarkedLabel l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      definable_exists_of_reindexing (S + T) * definable_exists_of_reindexing (S - T) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 = (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 ∧
        (definable_exists_of_reindexing (S + T) + definable_exists_of_reindexing (S - T)) * (definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2 =
          2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T

def cubic_derivative_difference_identity : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] (l row_state_condition complex_cross_ratio : characteristic_locus),
    2 * (row_state_condition + complex_cross_ratio) * (row_state_condition * complex_cross_ratio + l) + 4 * exists_adjoin_generator_smul_sq l * row_state_condition * complex_cross_ratio =
      2 * complex_cross_ratio * (row_state_condition - complex_cross_ratio) ^ 2 + 2 * (derivative (f l)).eval complex_cross_ratio * (row_state_condition - complex_cross_ratio) + 4 * (f l).eval complex_cross_ratio

def weierstrass_number_field_condition : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ T : (MarkedLabel l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (definable_exists_of_reindexing T) ≠ 0 ∧ definable_exists_of_reindexing (2 • T) = (definable_exists_of_reindexing T ^ 2 - l) ^ 2 / (4 * (f l).eval (definable_exists_of_reindexing T))

def weierstrass_reduction_condition_26 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (MarkedLabel l).toAffine.Point, T ≠ 0 → T ≠ paired_compatibility_data l hl → definable_exists_of_reindexing (T + paired_compatibility_data l hl) = l / definable_exists_of_reindexing T

def weierstrass_local_bound_2 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ S T : (MarkedLabel l).toAffine.Point, S ≠ 0 → T ≠ 0 → definable_exists_of_reindexing S * definable_exists_of_reindexing T ≠ l →
      (S + T ≠ 0 → definable_exists_of_reindexing (S + T) ≠ 0) ∧ (S - T ≠ 0 → definable_exists_of_reindexing (S - T) ≠ 0) ∧
        Polynomial.C ((definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2) * (X - Polynomial.C (definable_exists_of_reindexing (S + T))⁻¹) *
            (X - Polynomial.C (definable_exists_of_reindexing (S - T))⁻¹) =
          Polynomial.C ((definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T) * X +
            Polynomial.C ((definable_exists_of_reindexing S - definable_exists_of_reindexing T) ^ 2)

def weierstrass_torsion_valuation_bound_1 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation characteristic_locus Γ₀) (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (T : (MarkedLabel l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (definable_exists_of_reindexing T) * v (n : characteristic_locus) ^ 2 ≤ max 1 (v l)

def weierstrass_global_bound_3 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (MarkedLabel l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖definable_exists_of_reindexing T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def weierstrass_number_field_condition_14 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (O : ValuationSubring characteristic_locus) (l : characteristic_locus)
    (n : ℕ), 0 < n → O.valuation (2 * (n : characteristic_locus)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (MarkedLabel l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (definable_exists_of_reindexing T) ≤ 1 ∧ O.valuation (V.derivation_expansion_with_integral_remainder T) ≤ 1

def torsion_point_valuation_eq_one : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (O : ValuationSubring characteristic_locus) (l : characteristic_locus)
    (n : ℕ), 0 < n → O.valuation (2 * (n : characteristic_locus)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (MarkedLabel l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.derivation_expansion_with_integral_remainder T) = 1

def torsion_difference_valuation_eq_one : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (O : ValuationSubring characteristic_locus) (l : characteristic_locus)
    (n : ℕ), 0 < n → O.valuation (2 * (n : characteristic_locus)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (MarkedLabel l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (definable_exists_of_reindexing S - definable_exists_of_reindexing T) = 1

def curve_point_bound_3 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (w : AddValuation characteristic_locus (WithTop ℤ))
    (l : characteristic_locus) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C] (K0 : Subfield characteristic_locus) (e wl : ℕ),
      w (2 * (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (polynomial_ideal_point_set_condition l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (MarkedLabel l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (definable_exists_of_reindexing T) = 0)) ∧ paired_compatibility_data l hl ∉ C0 ∧
            valuation_pow_degree_le_of_total_degree_le l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def weierstrass_arithmetic_condition_3 : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C], paired_compatibility_data l hl ∉ C →
      V.recursive_weight_bound l C = (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) * l +
        ∑ᶠ T ∈ marked_points l C, (2 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing (T + paired_compatibility_data l hl) + 3 * definable_exists_of_reindexing (T + paired_compatibility_data l hl) ^ 2)

def subgroup_invariant_mem_of_coeff_mem : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C], paired_compatibility_data l hl ∉ C →
      ∀ K0 : Subfield characteristic_locus, l ∈ K0 → (∀ i : ℕ, (polynomial_ideal_point_set_condition l C).coeff i ∈ K0) → V.recursive_weight_bound l C ∈ K0

def subgroup_invariant_valuation_formula : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (w : AddValuation characteristic_locus (WithTop ℤ))
    (l : characteristic_locus), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      (∀ T ∈ marked_points l C, w (definable_exists_of_reindexing T) = 0) → w (V.recursive_weight_bound l C) = valuation_pow_degree_le_of_total_degree_le l C • w l

end

end residue_matrix_condition_6.C
