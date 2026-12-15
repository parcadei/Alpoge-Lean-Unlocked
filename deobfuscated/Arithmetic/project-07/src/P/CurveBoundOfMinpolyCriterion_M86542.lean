module
public import P.CombinedGrowthBound_M05358

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1

namespace integer_set_card_bound_of_size_bound

theorem curve_bound_of_minpoly_criterion {U : ℕ → ℕ} (hU : uniform_polynomial_bound_18 U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : Corollaries_1.Curves_1.IsCurveFunctionField ℚ K)
    (hg : 2 ≤ Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K) (hM : Corollaries_1.Curves_1.IntegralProjectiveFamily P t y) (hD : Corollaries_1.Curves_1.DegreeLe_1 P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (int_109 : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => int_109 p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end integer_set_card_bound_of_size_bound

theorem polynomial_expansion_1 : integer_set_card_bound_of_size_bound := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, house_zero_2, hlo_133⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    integer_set_card_bound_of_size_bound.curve_bound_of_minpoly_criterion hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact house_zero_2 x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => hlo_133 w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1
