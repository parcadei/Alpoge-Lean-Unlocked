import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.CurvePointBound_M13907
import P.ExistsUniformTraceBound_M54329

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.C.AnalyticWeierstrass_1

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]

def valuation_bound_of_log_gap (e w r : characteristic_locus) : characteristic_locus := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def lie_representation_of_adjoint_generation {l : characteristic_locus} (T : (MarkedLabel l).toAffine.Point) (j : ℕ) : characteristic_locus := definable_exists_of_reindexing T * (definable_exists_of_reindexing (j • T))⁻¹

theorem ternary_polynomial_expansion {l : characteristic_locus} (T : (MarkedLabel l).toAffine.Point) : lie_representation_of_adjoint_generation T 0 = 0 := by
  simp [lie_representation_of_adjoint_generation, WeierstrassEquations.affine_point_map_zero]

theorem point_representation_one {l : characteristic_locus} (T : (MarkedLabel l).toAffine.Point) (h : definable_exists_of_reindexing T ≠ 0) : lie_representation_of_adjoint_generation T 1 = 1 := by
  simp [lie_representation_of_adjoint_generation, h]

theorem torsion_representation_eq_zero {l : characteristic_locus} (T : (MarkedLabel l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    lie_representation_of_adjoint_generation T j = 0 := by
  simp [lie_representation_of_adjoint_generation, h, WeierstrassEquations.affine_point_map_zero]

theorem weierstrass_addition_of_ne [CharZero characteristic_locus] (l : characteristic_locus) (hl : l ≠ 0) (level_ne_one : l ≠ 1) (S T : (MarkedLabel l).toAffine.Point)
    (hT : T ≠ 0) (h_loc_6446 : definable_exists_of_reindexing T ≠ 0) (hS : S ≠ 0 → definable_exists_of_reindexing S ≠ 0) (eva_108 : definable_exists_of_reindexing S * definable_exists_of_reindexing T ≠ l) :
    (S + T ≠ 0 → definable_exists_of_reindexing (S + T) ≠ 0) ∧
      definable_exists_of_reindexing T * (definable_exists_of_reindexing (S + T))⁻¹ + definable_exists_of_reindexing T * (definable_exists_of_reindexing (S - T))⁻¹ =
        valuation_bound_of_log_gap (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (definable_exists_of_reindexing T * (definable_exists_of_reindexing S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, WeierstrassEquations.invariant_neg_point, WeierstrassEquations.affine_point_map_zero, inv_zero, mul_zero]
    refine ⟨fun _ => h_loc_6446, ?_⟩
    rw [mul_inv_cancel₀ h_loc_6446]
    unfold valuation_bound_of_log_gap
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := polynomial_field_condition_11 characteristic_locus l hl level_ne_one S T hS0 hT eva_108
    refine ⟨h1, ?_⟩
    have hne' : definable_exists_of_reindexing S * definable_exists_of_reindexing T - l ≠ 0 := sub_ne_zero.mpr eva_108
    have hc : (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 * ((definable_exists_of_reindexing (S + T))⁻¹ + (definable_exists_of_reindexing (S - T))⁻¹) =
        2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [WeierstrassEquations.exists_hermitian_quadratic_potential] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (definable_exists_of_reindexing (S + T))⁻¹ + (definable_exists_of_reindexing (S - T))⁻¹ =
        (2 * (definable_exists_of_reindexing S + definable_exists_of_reindexing T) * (definable_exists_of_reindexing S * definable_exists_of_reindexing T + l) + 4 * exists_adjoin_generator_smul_sq l * definable_exists_of_reindexing S * definable_exists_of_reindexing T) /
          (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (definable_exists_of_reindexing T)⁻¹ ^ 2 * (definable_exists_of_reindexing T * (definable_exists_of_reindexing S)⁻¹) = (definable_exists_of_reindexing S * definable_exists_of_reindexing T - l) / (definable_exists_of_reindexing S * definable_exists_of_reindexing T) := by
      field_simp
      try ring
    unfold valuation_bound_of_log_gap
    rw [key]
    field_simp
    try ring

end

end residue_matrix_condition_6.C.AnalyticWeierstrass_1
