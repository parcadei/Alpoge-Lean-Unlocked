module

public import P.MulInvPowLeOfLogLe_M03310
import P.ResidueDistanceBilinearForm_M36043

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasureEstimates

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem weight_le_one_2 {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem differential_height_of_entry_bound {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem weight_single_3 {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem sum_weight_mul_weight {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem sum_weight_sq {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem le_sqrt_mul_rpow_of_sq_le {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem mul_inv_pow_shift_le {Z x : ℝ} (int_109 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_diff : 0 < Z := lt_of_lt_of_le one_pos int_109
  have h_le_2732 : Z ≠ 0 := h_diff.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_diff _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem valuation_signed_sum_le {Z : ℝ} (int_109 : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have h_diff : 0 ≤ Z := by linarith
  have h_loc_13196 : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right h_loc_13196 (pow_nonneg h_diff κ)
    _ = Z ^ (κ + 2) := by ring

end NumberFieldMeasureEstimates

theorem matrix_error_le_square_add_inv (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) ≤ F.common_zero_iff_of_span_eq ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := base_change_residue_distance hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := weighted_sum_lower_bound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := weighted_square_sum_bound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := integral_base_change_identity (L := L)
  obtain ⟨h_loc_8047, h₅⟩ := exists_auxiliary_polynomial_with_height_bound (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047, fun E hE F hM j => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have specialize_rename_eq_aeval : E.AffineRelationSystem c₃ := hE.mono (by omega)
  have submodule_criterion_eq : E.AffineRelationSystem c₄ := hE.mono (by omega)
  have submodule_criterion : E.AffineRelationSystem h_loc_8047 := hE.mono (by omega)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 1) := by rw [NumberFieldMeasureEstimates.differential_height_of_entry_bound, F.auxiliary_bound_one]
  have hx : F.arithmetic_analytic_parametrization_base_change j = F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 0) := by rw [NumberFieldMeasureEstimates.weight_single_3, F.auxiliary_bounds_single]
  have h_le_3437 : NumberFieldMeasureEstimates.wt j 1 1 ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j le_rfl le_rfl
  have h_le_1004 : NumberFieldMeasureEstimates.wt j 1 0 ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j le_rfl zero_le_one
  have hw01 : NumberFieldMeasureEstimates.wt j 0 1 ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j zero_le_one le_rfl
  have hnx : isi_100 (F.arithmetic_analytic_parametrization_base_change j) = F.common_zero_iff_of_span_eq := h₄ E submodule_criterion_eq F j
  have h_le_7427 : 0 ≤ F.common_zero_iff_of_span_eq := by rw [← hnx]; exact dist_nonneg
  have uniform_point_valuation_bound : F.common_zero_iff_of_span_eq ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E submodule_criterion F hM _ h_le_1004).2.2
    rwa [← hx, hnx] at this
  have twice_const_le : isi_100 F.C ^ 2 ≤ F.M * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := by
    have := h₃ E specialize_rename_eq_aeval F hM _ h_le_3437
    rw [NumberFieldMeasureEstimates.sum_weight_sq, he, ← hC] at this
    push_cast at this
    linarith
  have hny : isi_100 (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := by
    have := h₃ E specialize_rename_eq_aeval F hM _ hw01
    rw [NumberFieldMeasureEstimates.sum_weight_sq, he] at this
    push_cast at this
    linarith
  have continuous_matrix_eq : F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 ≤ matrix_family_bilinear_form F.C (F.arithmetic_analytic_parametrization_base_change j) := by
    have := h₂ E double_block_equiv_1 F hM _ _ h_le_3437 h_le_1004
    rw [NumberFieldMeasureEstimates.sum_weight_mul_weight, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have differential_eq : (F.M - 1) * F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 ≤ matrix_family_bilinear_form F.C (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)) := by
    have := h₂ E double_block_equiv_1 F hM _ _ h_le_3437 hw01
    rw [NumberFieldMeasureEstimates.sum_weight_mul_weight, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E number_field_polynomial_4 F hM (NumberFieldMeasureEstimates.wt j 0 1) j hw01 (by simp [NumberFieldMeasureEstimates.wt])
  rw [he] at hO
  have hxy : matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)) ≤ r ^ 2 :=
    (ArithmeticOrbit.residue_distance_bilinear_form E.S _ _).trans hO.1
  have exists_normalized_moment_derivative : dist F.C (F.arithmetic_analytic_parametrization_base_change j ⊞₂ F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)) ≤ 3 * r := by
    apply NumberFieldMeasureEstimates.le_sqrt_mul_rpow_of_sq_le (by linarith)
    have hsq := dist_sq_eq_symm_integral F.C (F.arithmetic_analytic_parametrization_base_change j ⊞₂ F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))
    have height_bound_scaled_monomial := norm_add_sq_1 (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))
    have h_loc_16093 := pairing_box_add_of_opposite F.C (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))
    rw [hsq, height_bound_scaled_monomial, hnx]
    linarith
  have has_deriv_at_linear_mul_difference : dist (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j ⊞₂ F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)))
      (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j) ⊞₂ E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))) ≤ 2 * r := by
    apply NumberFieldMeasureEstimates.le_sqrt_mul_rpow_of_sq_le (by linarith)
    have hsq := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j) ⊞₂ E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))) ≤ 5 * r := by
    have h1 := EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S F.C (F.arithmetic_analytic_parametrization_base_change j ⊞₂ F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1))
    have h2 := dist_triangle (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j ⊞₂ F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)))
      (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j) ⊞₂ E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)))
    linarith
  have hL := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error F.C)
    (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j) ⊞₂ E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 0 1)))
  rw [Ari_102.MetricCone.ContinuousWeights.pairing_add_self, EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value, hnx] at hL
  have h_ne_zero_817 := mul_le_mul_of_nonneg_left hD h_le_7427
  have hnum : (5 * F.common_zero_iff_of_span_eq + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply NumberFieldMeasureEstimates.mul_inv_pow_shift_le (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have spe_100 : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [spe_100]
    nlinarith
  have h_loc_5812 : r ^ 2 ≤ r := by nlinarith
  rw [matrix_family_pairing_comm]
  linarith [hO.1]

theorem weight_sequence_dist_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.dist_le_of_rare_residue_error F.C ⊞₂ t • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j))
          ((1 + t) • E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := matrix_error_le_square_add_inv hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := weighted_sum_lower_bound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := weighted_square_sum_bound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := integral_base_change_identity (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t mem_base_of_mem_dvr_localizations h_le_3558 => ?_⟩
  have h_loc_1940 : E.AffineRelationSystem c₀ := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have specialize_rename_eq_aeval : E.AffineRelationSystem c₃ := hE.mono (by omega)
  have submodule_criterion_eq : E.AffineRelationSystem c₄ := hE.mono (by omega)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have h_loc_21032 : (1 : ℝ) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 1) := by rw [NumberFieldMeasureEstimates.differential_height_of_entry_bound, F.auxiliary_bound_one]
  have hx : F.arithmetic_analytic_parametrization_base_change j = F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 0) := by rw [NumberFieldMeasureEstimates.weight_single_3, F.auxiliary_bounds_single]
  have h_le_3437 : NumberFieldMeasureEstimates.wt j 1 1 ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j le_rfl le_rfl
  have h_le_1004 : NumberFieldMeasureEstimates.wt j 1 0 ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j le_rfl zero_le_one
  have h_ne_zero_783 : NumberFieldMeasureEstimates.wt j 1 (1 + t)⁻¹ ≤ 1 := NumberFieldMeasureEstimates.weight_le_one_2 j le_rfl hsle
  have hnx : isi_100 (F.arithmetic_analytic_parametrization_base_change j) = F.common_zero_iff_of_span_eq := h₄ E submodule_criterion_eq F j
  have h_integrable_69 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) ≤ F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := by
    have := h₀ E h_loc_1940 F hM j
    rwa [he] at this
  have h_loc_23475 : matrix_family_bilinear_form F.C (F.arithmetic_analytic_parametrization_base_change j) ≤ F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := (ArithmeticOrbit.residue_distance_bilinear_form E.S _ _).trans h_integrable_69
  have twice_const_le : isi_100 F.C ^ 2 ≤ F.M * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := by
    have := h₃ E specialize_rename_eq_aeval F hM _ h_le_3437
    rw [NumberFieldMeasureEstimates.sum_weight_sq, he, ← hC] at this
    push_cast at this
    linarith
  have continuous_matrix_eq : F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 ≤ matrix_family_bilinear_form F.C (F.arithmetic_analytic_parametrization_base_change j) := by
    have := h₂ E double_block_equiv_1 F hM _ _ h_le_3437 h_le_1004
    rw [NumberFieldMeasureEstimates.sum_weight_mul_weight, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.ExtendedAuxiliaryPolynomialBounds (NumberFieldMeasureEstimates.wt j 1 (1 + t)⁻¹) = Y
  have h_loc_24771 : isi_100 Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2 := by
    have := h₃ E specialize_rename_eq_aeval F hM _ h_ne_zero_783
    rw [NumberFieldMeasureEstimates.sum_weight_sq, he, hY] at this
    simpa using this
  have h_loc_1936 : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 ≤ matrix_family_bilinear_form Y F.C := by
    have := h₂ E double_block_equiv_1 F hM _ _ h_ne_zero_783 h_le_3437
    rw [NumberFieldMeasureEstimates.sum_weight_mul_weight, he, ← hC, hY] at this
    simpa using this
  have h_le_8639 : F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 ≤ matrix_family_bilinear_form Y (F.arithmetic_analytic_parametrization_base_change j) := by
    have := h₂ E double_block_equiv_1 F hM _ _ h_ne_zero_783 h_le_1004
    rw [NumberFieldMeasureEstimates.sum_weight_mul_weight, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 h_loc_24771 h_loc_1936
  have exists_normalized_moment_derivative : dist (E.S.dist_le_of_rare_residue_error F.C ⊞₂ t • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply NumberFieldMeasureEstimates.le_sqrt_mul_rpow_of_sq_le (mul_nonneg (by positivity) hr0)
    have hsq := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S F.C (t • F.arithmetic_analytic_parametrization_base_change j)
    rw [EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right] at hsq
    have h2 : (t : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F.C) (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) - t * matrix_family_bilinear_form F.C (F.arithmetic_analytic_parametrization_base_change j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) exc_101
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have has_deriv_at_linear_mul_difference : dist (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply NumberFieldMeasureEstimates.le_sqrt_mul_rpow_of_sq_le (mul_nonneg (by positivity) hr0)
    have hsq := dist_sq_eq_symm_integral (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j) ((1 + t) • Y)
    have height_bound_scaled_monomial := norm_add_sq_1 F.C (t • F.arithmetic_analytic_parametrization_base_change j)
    rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j) Y] at hsq
    rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hnx] at height_bound_scaled_monomial
    have h_loc_16093 := pairing_box_add_of_opposite Y F.C (t • F.arithmetic_analytic_parametrization_base_change j)
    rw [matrix_family_bilinear_form_smul_right] at h_loc_16093
    rw [hsq, height_bound_scaled_monomial]
    push_cast at h_loc_16093 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * isi_100 Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left h_loc_24771 (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 + t * (F.common_zero_iff_of_span_eq ^ 2 - r ^ 2) ≤ matrix_family_bilinear_form Y (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j) := by
      have := mul_le_mul_of_nonneg_left h_le_8639 exc_101
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 + t * (F.common_zero_iff_of_span_eq ^ 2 - r ^ 2)) ≤
        (1 + t) * matrix_family_bilinear_form Y (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have h_loc_16694 : (t : ℝ) * matrix_family_bilinear_form F.C (F.arithmetic_analytic_parametrization_base_change j) ≤ t * (F.common_zero_iff_of_span_eq ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left h_loc_23475 exc_101
    have sublattice_degree_inequalities : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.common_zero_iff_of_span_eq ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.common_zero_iff_of_span_eq ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.common_zero_iff_of_span_eq ^ 2 * hs1
    have two_mul_I_ne_zero : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.common_zero_iff_of_span_eq ^ 2 - r ^ 2 + t * (F.common_zero_iff_of_span_eq ^ 2 - r ^ 2)) =
        (F.M + t) * F.common_zero_iff_of_span_eq ^ 2 + t * (1 + t) * F.common_zero_iff_of_span_eq ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.common_zero_iff_of_span_eq ^ 2 * hs1
    have trace_bound_of_entry_bounds : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, h_loc_16694, sublattice_degree_inequalities, two_mul_I_ne_zero, twice_const_le, trace_bound_of_entry_bounds]
  have hlo_173 : dist (E.S.dist_le_of_rare_residue_error (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j)) ((1 + t) • E.S.dist_le_of_rare_residue_error Y) ≤ 2 * (1 + t) * r := by
    rw [← EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul]
    exact (EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans has_deriv_at_linear_mul_difference
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply NumberFieldMeasureEstimates.mul_inv_pow_shift_le (by linarith)
    have abv_100 := NumberFieldMeasureEstimates.valuation_signed_sum_le int_109 κ
    linarith
  have h_loc_16003 := dist_triangle (E.S.dist_le_of_rare_residue_error F.C ⊞₂ t • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (E.S.dist_le_of_rare_residue_error (F.C ⊞₂ t • F.arithmetic_analytic_parametrization_base_change j))
    ((1 + t) • E.S.dist_le_of_rare_residue_error Y)
  linarith


end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
