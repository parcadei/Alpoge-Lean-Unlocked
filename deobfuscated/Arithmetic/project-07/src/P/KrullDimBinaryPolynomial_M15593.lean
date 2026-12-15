module
public import P.WeightedLinearOperator_M29572
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace plane_curve_dimension_bound

theorem aeval_weighted_linear_operator (G : ℚ[X][X]) :
    MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X]) (weighted_linear_operator G) = G := by
  unfold weighted_linear_operator
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom
    (MvPolynomial.X 1)
  have hC : ((MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) = Polynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h hC
  rw [h, hC]
  simp

theorem weighted_linear_operator_ne_zero {G : ℚ[X][X]} (hG : G ≠ 0) : weighted_linear_operator G ≠ 0 := by
  intro h
  apply hG
  rw [← aeval_weighted_linear_operator G, h, map_zero]

theorem krull_dim_binary_polynomial : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end plane_curve_dimension_bound

open plane_curve_dimension_bound in
theorem plane_curve_dimension_bound_1 : plane_curve_dimension_bound := by
  intro G hG
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (weighted_linear_operator_ne_zero hG))
  rw [krull_dim_binary_polynomial] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {weighted_linear_operator G}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
