import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.RationalCoefficients

variable {characteristic_locus : Type} [Field characteristic_locus] (d e : Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus))

theorem derivation_two_eq_zero (D : Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus)) : D (2 : RatFunc characteristic_locus) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem derivation_three_eq_zero (D : Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus)) : D (3 : RatFunc characteristic_locus) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem uniformized_map_torsion (exists_ring_realization_of_stabilizer exists_residue_hom arithmetic_lie_lift X F constraint_indicator_product : RatFunc characteristic_locus) (h_loc_10630 : d F = constraint_indicator_product) (hdi_100 : d exists_ring_realization_of_stabilizer = 0) (hdr : d exists_residue_hom = 0)
    (hdn : d arithmetic_lie_lift = 0) (hV2 : F * d X ^ 2 = arithmetic_lie_lift * (X ^ 3 - 3 * exists_ring_realization_of_stabilizer * X + 2 * exists_residue_hom)) (hX1 : d X ≠ 0) :
    constraint_indicator_product * d X + 2 * F * d (d X) = 3 * arithmetic_lie_lift * (X ^ 2 - exists_ring_realization_of_stabilizer) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, h_loc_10630, hdi_100, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem rational_function_derivation_identity (x lie_hom_of_commutator normalized_coordinate_ratio exists_ring_realization_of_stabilizer exists_residue_hom arithmetic_lie_lift padic_series_coeff shifted_commutator_sandwich_eq_zero mul_106 CompatibleLieEmbedding X F constraint_indicator_product : RatFunc characteristic_locus)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d lie_hom_of_commutator = 0) (h_le_2620 : e lie_hom_of_commutator = 1)
    (hdi_100 : d exists_ring_realization_of_stabilizer = 0) (heq : e exists_ring_realization_of_stabilizer = 2 * exists_ring_realization_of_stabilizer * shifted_commutator_sandwich_eq_zero - 2 * exists_residue_hom * mul_106)
    (hdr : d exists_residue_hom = 0) (torsion_points_modular_matrix_property : e exists_residue_hom = 3 * exists_residue_hom * shifted_commutator_sandwich_eq_zero - 3 * exists_ring_realization_of_stabilizer ^ 2 * mul_106)
    (hdn : d arithmetic_lie_lift = 0) (smo_100 : e arithmetic_lie_lift = 0) (hda : d padic_series_coeff = 0) (h_arg_10050 : d shifted_commutator_sandwich_eq_zero = 0) (h_arg_7401 : d mul_106 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - lie_hom_of_commutator)) (dimension_eq : constraint_indicator_product = 3 * x ^ 2 - 2 * (1 + lie_hom_of_commutator) * x + lie_hom_of_commutator)
    (hV1 : X = x + normalized_coordinate_ratio - (constraint_indicator_product * CompatibleLieEmbedding + 2 * F * d CompatibleLieEmbedding))
    (hV2 : F * d X ^ 2 = arithmetic_lie_lift * (X ^ 3 - 3 * exists_ring_realization_of_stabilizer * X + 2 * exists_residue_hom))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * padic_series_coeff * lie_hom_of_commutator * (lie_hom_of_commutator - 1) = 1) :
    constraint_indicator_product * ((e X - (mul_106 * X ^ 2 + shifted_commutator_sandwich_eq_zero * X - 2 * exists_ring_realization_of_stabilizer * mul_106) + 2 * padic_series_coeff * x * (x - 1) * d X -
               mul_106 * F * CompatibleLieEmbedding * d X) / (d X * F)) +
      2 * F * d ((e X - (mul_106 * X ^ 2 + shifted_commutator_sandwich_eq_zero * X - 2 * exists_ring_realization_of_stabilizer * mul_106) + 2 * padic_series_coeff * x * (x - 1) * d X -
          mul_106 * F * CompatibleLieEmbedding * d X) / (d X * F)) =
      (shifted_commutator_sandwich_eq_zero - mul_106 * normalized_coordinate_ratio - 2 * padic_series_coeff * lie_hom_of_commutator) + (2 * padic_series_coeff - mul_106) * x := by
  have h_loc_10630 : d F = constraint_indicator_product := by
    rw [hF, dimension_eq]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_le_2620]
    ring
  have analytic_differentiability_14 := uniformized_map_torsion d exists_ring_realization_of_stabilizer exists_residue_hom arithmetic_lie_lift X F constraint_indicator_product h_loc_10630 hdi_100 hdr hdn hV2 hX1
  have intertwine_transformed_operator := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, heF, heq, torsion_points_modular_matrix_property, smo_100, ← hcomm X] at intertwine_transformed_operator
  obtain ⟨z, h_arg_1171⟩ : ∃ z, z = (e X - (mul_106 * X ^ 2 + shifted_commutator_sandwich_eq_zero * X - 2 * exists_ring_realization_of_stabilizer * mul_106) + 2 * padic_series_coeff * x * (x - 1) * d X -
      mul_106 * F * CompatibleLieEmbedding * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← h_arg_1171]
  have hz : z * (d X * F) = e X - (mul_106 * X ^ 2 + shifted_commutator_sandwich_eq_zero * X - 2 * exists_ring_realization_of_stabilizer * mul_106) + 2 * padic_series_coeff * x * (x - 1) * d X -
      mul_106 * F * CompatibleLieEmbedding * d X := by
    rw [h_arg_1171]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have h_lt_573 := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_loc_10630, hdx, hdi_100, hda, h_arg_10050, h_arg_7401] at h_lt_573
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * h_lt_573 +
    (-z * F * d X + 2 * padic_series_coeff * x * (x - 1) * d X - mul_106 * F * CompatibleLieEmbedding * d X) * analytic_differentiability_14 -
    3 * arithmetic_lie_lift * (X ^ 2 - exists_ring_realization_of_stabilizer) * hz + intertwine_transformed_operator - (3 * mul_106 * X + 3 * shifted_commutator_sandwich_eq_zero) * hV2 - mul_106 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF dimension_eq
  ring1

theorem rat_func_derivation_identity (x lie_hom_of_commutator normalized_coordinate_ratio exists_ring_realization_of_stabilizer arithmetic_lie_lift padic_series_coeff CompatibleLieEmbedding X F constraint_indicator_product : RatFunc characteristic_locus)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d lie_hom_of_commutator = 0) (h_le_2620 : e lie_hom_of_commutator = 1)
    (hdn : d arithmetic_lie_lift = 0) (factorial_smul_divided_power : d normalized_coordinate_ratio = 0) (hda : d padic_series_coeff = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - lie_hom_of_commutator)) (dimension_eq : constraint_indicator_product = 3 * x ^ 2 - 2 * (1 + lie_hom_of_commutator) * x + lie_hom_of_commutator)
    (hV1 : X = x + normalized_coordinate_ratio - (constraint_indicator_product * CompatibleLieEmbedding + 2 * F * d CompatibleLieEmbedding))
    (analytic_differentiability_14 : constraint_indicator_product * d X + 2 * F * d (d X) = 3 * arithmetic_lie_lift * (X ^ 2 - exists_ring_realization_of_stabilizer))
    (hη : e X = (2 * padic_series_coeff * X ^ 2 + 2 * padic_series_coeff * (normalized_coordinate_ratio + lie_hom_of_commutator) * X - 2 * exists_ring_realization_of_stabilizer * (2 * padic_series_coeff)) -
      2 * padic_series_coeff * x * (x - 1) * d X + 2 * padic_series_coeff * F * CompatibleLieEmbedding * d X)
    (hn : arithmetic_lie_lift ≠ 0) (ha : 2 * padic_series_coeff * lie_hom_of_commutator * (lie_hom_of_commutator - 1) = 1) :
    constraint_indicator_product * (e CompatibleLieEmbedding + padic_series_coeff * (d X / arithmetic_lie_lift + (X + 3 * x - 2 - normalized_coordinate_ratio) * CompatibleLieEmbedding + 2 * x * (x - 1) * d CompatibleLieEmbedding - 1)) +
      2 * F * d (e CompatibleLieEmbedding + padic_series_coeff * (d X / arithmetic_lie_lift + (X + 3 * x - 2 - normalized_coordinate_ratio) * CompatibleLieEmbedding + 2 * x * (x - 1) * d CompatibleLieEmbedding - 1)) =
      (e normalized_coordinate_ratio - padic_series_coeff * (normalized_coordinate_ratio ^ 2 + 2 * lie_hom_of_commutator * normalized_coordinate_ratio + lie_hom_of_commutator - exists_ring_realization_of_stabilizer)) + 0 * x := by
  have h_loc_10630 : d F = constraint_indicator_product := by
    rw [hF, dimension_eq]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_le_2620]
    ring
  have h_loc_5778 : d constraint_indicator_product = 6 * x - 2 * (1 + lie_hom_of_commutator) := by
    rw [dimension_eq]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_loc_1591 : e constraint_indicator_product = -(2 * x - 1) := by
    rw [dimension_eq]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, derivation_two_eq_zero, derivation_three_eq_zero,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, h_le_2620]
    ring
  have h_loc_11023 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hex, heF, h_loc_1591,
    ← hcomm CompatibleLieEmbedding] at h_loc_11023
  have h_loc_24071 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, derivation_two_eq_zero, smul_eq_mul, hdx, factorial_smul_divided_power, h_loc_10630, h_loc_5778] at h_loc_24071
  have hinv : arithmetic_lie_lift * arithmetic_lie_lift⁻¹ = 1 := mul_inv_cancel₀ hn
  have h_loc_194 : constraint_indicator_product * (d X * arithmetic_lie_lift⁻¹) + 2 * F * (d (d X) * arithmetic_lie_lift⁻¹) = 3 * (X ^ 2 - exists_ring_realization_of_stabilizer) := by
    linear_combination arithmetic_lie_lift⁻¹ * analytic_differentiability_14 + 3 * (X ^ 2 - exists_ring_realization_of_stabilizer) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, derivation_two_eq_zero,
    derivation_three_eq_zero, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, factorial_smul_divided_power, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_loc_24071 h_loc_194 hη ⊢
  subst h_loc_24071
  subst hV1
  subst hF dimension_eq
  linear_combination h_loc_11023 - hη + padic_series_coeff * h_loc_194 - ((2 * x - 1) * CompatibleLieEmbedding + 2 * x * (x - 1) * d CompatibleLieEmbedding) * ha

end residue_matrix_condition_6.V.RationalCoefficients
