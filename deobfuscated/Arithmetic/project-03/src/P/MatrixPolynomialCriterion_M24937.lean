module
public import P.PolynomialConditionOfDivisorSpaces_M11396

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open valuation_level_condition

private theorem prod_coordinate_factor_eq_pow {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), coordinate_factor_2 u i = u ^ g := by
  simp [Fin.prod_univ_succ, coordinate_factor_2]

private theorem map_coordinate_factor {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (coordinate_factor_2 u i) = coordinate_factor_2 (f u) i := by
  unfold coordinate_factor_2
  split_ifs <;> simp

theorem matrix_polynomial_criterion_1 : polynomial_support_condition_7 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_arg_11444 φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have stable_subspace_of_commuting_span : ∀ E, φ.onBase (π.polynomial_eq_1.minor E) = π'.polynomial_eq_1.minor E := fun E => by
    rw [π.scaled_minor_formula, π'.scaled_minor_formula, hR]
  have hu : IsUnit (π'.polynomial_eq_1.minor π.base) := stable_subspace_of_commuting_span π.base ▸ π.polynomial_compatibility_7.map φ.onBase
  have dif_105 := (hF B' K _ _ _ _ π'.polynomial_eq_1 π'.injective).2.2.2 π.base π'.base
  have h_loc_21243 : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.weighted_norm_mul_le b * π'.polynomial_eq_1.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.polynomial_eq_1.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (coordinate_factor_2 (π'.polynomial_eq_1.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [CompatibleCoordinateModel.exists_nonzero_coeff_expansion, CompatibleCoordinateModel.weighted_norm_mul_le, map_mul, stable_subspace_of_commuting_span, map_coordinate_factor φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, CompatibleCoordinateModel.weighted_norm_mul_le] using h
  have := congrArg (fun M => algebraMap B' T' (π'.polynomial_eq_1.minor π'.base) * M.det) h_loc_21243
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, CompatibleCoordinateModel.weighted_norm_mul_le, prod_coordinate_factor_eq_pow] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.polynomial_eq_1.minor π.base ^ g * x)) dif_105
  refine (((π'.polynomial_compatibility_7.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
