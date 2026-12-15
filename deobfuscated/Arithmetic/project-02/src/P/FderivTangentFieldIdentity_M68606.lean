import P.MapPowAndAevalOfMapMulRight_M02207
import P.FormallyUnramifiedDerivativeQuotient_M14316
import P.BogomolovMiyaokaYauCondition_M52319
import P.Tower_M09886
import P.PointTransferHypotheses_M95922

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open SmoothCurve_1 hiding X H
open Polynomial NumberField EquivariantVectorCovectorFamily
namespace PolynomialAdjunction

def H (R : Type) [CommRing R] : R[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem weierstrass_discriminant_identity (R : Type) [CommRing R] : H R ^ 2 + 4 * X ^ 4 =
    X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 + 9 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  unfold H; ring

theorem monic_and_degree_eight (R : Type) [CommRing R] [Nontrivial R] :
    (H R ^ 2 + 4 * X ^ 4).Monic ∧ (H R ^ 2 + 4 * X ^ 4).natDegree = 8 := by
  rw [weierstrass_discriminant_identity]
  exact ⟨by monicity!, by compute_degree!⟩

theorem squarefree_quartic_expression : Squarefree (H ℚ ^ 2 + 4 * X ^ 4) := by
  refine Separable.squarefree ⟨C 103240⁻¹ * (102728 * X ^ 0 + (-158184) * X ^ 1 + 70222 * X ^ 2 + 222 * X ^ 3 + (-3042) * X ^ 4 + (-10666) * X ^ 5 + 33832 * X ^ 6),
    C 103240⁻¹ * (256 * X ^ 0 + (-24404) * X ^ 1 + 40657 * X ^ 2 + (-18668) * X ^ 3 + (-1168) * X ^ 4 + (-608) * X ^ 5 + 276 * X ^ 6 + (-4229) * X ^ 7), ?_⟩
  have h : (C 103240⁻¹ : ℚ[X]) * 103240 = 1 := by
    rw [← map_ofNat C, ← map_mul]; norm_num
  have d : derivative (H ℚ ^ 2 + 4 * X ^ 4) =
      8 * X ^ 7 + 14 * X ^ 6 + 18 * X ^ 5 + 20 * X ^ 4 + 36 * X ^ 3 + 12 * X ^ 2 + 6 * X + 2 := by
    rw [weierstrass_discriminant_identity]
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat,
      map_natCast]
    push_cast
    ring
  rw [d, weierstrass_discriminant_identity]
  linear_combination h

theorem fde_100 (R : Type) [CommRing R] : polynomial_pair_condition_5 (H R) (X ^ 4) := by
  intro k _ _ _ x v e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  have d1 : derivative (H R) = 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
    simp only [H, derivative_add, derivative_X_pow, derivative_X, derivative_one, map_natCast]
    push_cast
    ring
  have d2 : derivative (derivative (H R)) = 12 * X ^ 2 + 6 * X + 2 := by
    simp only [d1, derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat,
      map_natCast]
    push_cast
    ring
  have d3 : derivative (X ^ 4 : R[X]) = 4 * X ^ 3 := by
    simp only [derivative_X_pow, map_natCast]
    push_cast
    ring
  have analytic_complexity_bound : derivative (derivative (X ^ 4 : R[X])) = 12 * X ^ 2 := by
    simp only [d3, derivative_mul, derivative_ofNat]
    simp only [derivative_X_pow, map_natCast]
    push_cast
    ring
  rw [analytic_complexity_bound, d2, d1] at finite_prime_condition_of_max_valuation_diff
  rw [d3, d1] at spe_100
  simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  have a0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ^ 2 + 4 * x ^ 4 = 0 := by
    linear_combination (2 * v + (x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) * e2 - 4 * e1
  have a1 : 8 * x ^ 7 + 14 * x ^ 6 + 18 * x ^ 5 + 20 * x ^ 4 + 36 * x ^ 3 + 12 * x ^ 2 + 6 * x + 2 = 0 := by
    linear_combination 2 * (4 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1) * e2 - 4 * spe_100
  have a2 : 56 * x ^ 6 + 84 * x ^ 5 + 90 * x ^ 4 + 80 * x ^ 3 + 108 * x ^ 2 + 24 * x + 6 = 0 := by
    linear_combination 2 * finite_prime_condition_of_max_valuation_diff + 2 * (12 * x ^ 2 + 6 * x + 2) * e2
  have two : (2 : k) = 0 := by
    linear_combination ((-358) * x ^ 0 + 8 * x ^ 1 + (-332) * x ^ 2 + 300 * x ^ 3 + (-328) * x ^ 4) * a0 +
      (159 * x ^ 0 + (-69) * x ^ 1 + (-64) * x ^ 2 + 21 * x ^ 3 + (-211) * x ^ 4 + (-64) * x ^ 5) * a1 +
      (7 * x ^ 0 + (-46) * x ^ 1 + 62 * x ^ 2 + 23 * x ^ 3 + 14 * x ^ 4 + 30 * x ^ 5 + 15 * x ^ 6) * a2
  have b : 4 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
    linear_combination finite_prime_condition_of_max_valuation_diff + ((12 * x ^ 2 + 6 * x + 2) * v - 12 * x ^ 2) * two)
  refine one_ne_zero (α := k) ?_
  linear_combination -e2 - (x ^ 2 - x) * b + (v + 1 + 2 * x ^ 5) * two

theorem squarefree_of_map_of_monic {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F] {a : R[X]}
    (hm : a.Monic) (h : Squarefree (a.map (algebraMap R F))) : Squarefree a := by
  intro p hp
  have h1 := natDegree_eq_zero_of_isUnit (h (p.map (algebraMap R F)) (by
    rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hp))
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective R F)] at h1
  have h2 := hm.isUnit_leadingCoeff_of_dvd ((dvd_mul_right p p).trans hp)
  rw [eq_C_of_natDegree_eq_zero h1, isUnit_C]
  rwa [leadingCoeff, h1] at h2

end PolynomialAdjunction

open PolynomialAdjunction in
theorem scheme_condition_of_witt (exists_map_of_projective_relations : NormalLevelSubgroup) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval) : bogomolov_miyaoka_yau_condition := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_abs_condition_holds_2 hb _ squarefree_quartic_expression (monic_and_degree_eight ℚ).2
  have : CharZero K := algebraRat.charZero K
  have frame_residual : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have x0 : x ≠ 0 := fun h => hd.1 (h ▸ isAlgebraic_zero)
  have : IsPrincipalIdealRing (𝓞 ℚ) := .of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  have p2 : Prime (2 : (𝓞 ℚ)[X]) := by
    rw [← map_ofNat C, prime_C_iff, ← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_ofNat]
    exact Int.prime_two
  have sq : Squarefree (H (𝓞 ℚ) ^ 2 + 4 * X ^ 4) := squarefree_of_map_of_monic (F := ℚ) (monic_and_degree_eight _).1 (by
    simpa only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one,
      map_X] using squarefree_quartic_expression)
  have e := hd.2.2.1
  simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] at e
  obtain ⟨C, 𝒳, f, i, ⟨ε⟩, hS⟩ := transcendental_reciprocal_coprime (O := 𝓞 ℚ) exists_map_of_projective_relations hb exists_map_of_projective_relations.cramer hK hd.1 frame_residual
    (exists_auxiliary_constant hj p2 hd.1 hd.2.1 (by simpa only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X] using e)
      hd.2.2.2 sq (monic_and_degree_eight _).1 (fde_100 _))
    (exists_auxiliary_constant hj p2 hdr.1 hdr.2.1 (by
      simp only [H, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      rw [div_pow, e]
      field_simp
      ring) hdr.2.2.2 sq (monic_and_degree_eight _).1 (fde_100 _))
  exact ⟨C, 𝒳, f, i, (Nat.le_succ 2).trans (three_le_minpoly_criterion hb C K ε hK _ hli hreg), hS⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
