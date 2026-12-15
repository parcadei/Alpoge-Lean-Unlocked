module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.ProdScaledConjugatesEqMinpoly_M42902
public import P.ReprEqTraceMul_M01379
public import P.LinearFormTransform_M34812
public import P.FrameBaseChangeMap_M04316
public import P.LeftInverseLinearFormMatrix_M99479
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisConjugates_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem generated_sublattice_of_weight_parity {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem to_field_binary_monomial_row_nat_cast_one (Q e : ℕ) :
    toF (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) e) = weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, weighted_atlas_transform.binary_monomial_row]

omit [IsGalois ℚ L] in
theorem monomial_row_norm_le {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have h_loc_23428 : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [weighted_atlas_transform.binary_monomial_row, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, h_loc_23428]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem binary_monomial_row_map {k : ℕ} (E : h.IntegralUnimodularLifts k) {p : L × L} (hp : E.uniform_polynomial_criterion p) (j : ℕ) :
    (E.exi_113 p).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = (E.map_111 (j + 1)).map (weighted_atlas_transform.binary_monomial_row p (j + 1)) := by
  rw [E.toData_1.step_eq_map_binary_monomial hp, ArithmeticMeasure_12.coordinate_index_eq_succ h E (j := j) (a := (E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem adjoint_generation_succ {k : ℕ} (E : h.IntegralUnimodularLifts k) {p : L × L} (hp : E.uniform_polynomial_criterion p) (j : ℕ) :
    Fin_101.eta_100 ((E.exi_113 p).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) = E.lie_representation_of_adjoint_generation (j + 1) := by
  rw [binary_monomial_row_map h E hp j, ← E.toData_1.fiber_eq_map_binary_monomial (j + 1) hp, (E.toData_1.model_at_level (j + 1)).fiber_rank_eq hp.1,
    E.toData_1.polynomial_rank_eq]

theorem degree_filtration_add_adjoint {k : ℕ} (E : h.IntegralUnimodularLifts k) (j : ℕ) :
    Fin_101.eta_100 (E.map_111 (j + 1)) = Fin_101.eta_100 (E.map_111 j) + E.lie_representation_of_adjoint_generation (j + 1) := by
  simp [weighted_atlas_transform.Data_1.lie_representation_of_adjoint_generation]

theorem diagonal_degree_ratio_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) :
    e * E.lie_representation_of_adjoint_generation e - (E.toData_1.model_at_level e).coefficient_bound_of_algebraic_independence ≤ Fin_101.eta_100 (E.toData_1.map_product_le_add_degree_1 e e) := by
  have hm := (E.toData_1.model_at_level e).rank_difference_bound
  have ht := (E.toData_1.polynomial_measure_at_level_1 e).tendsto_of_controlled_product
  have := hm.ge_of_tendsto ht e
  rw [E.toData_1.polynomial_rank_eq] at this
  have hb : (E.toData_1.model_at_level e).b e = E.toData_1.map_product_le_add_degree_1 e e := rfl
  rw [hb] at this
  linarith

theorem rank_ratio_le_one (S : h.W.M.Sub Unit) : Fin_101.eta_100 S ≤ 1 := by
  calc _ ≤ Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone le_top
    _ = 1 := by rw [Fin_101.rank_top_eq_card, h.W.mass]; simp

theorem model_statistic_step_error : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.arithmetic_compatibility_of_three_comparisons →
    h.finite_model_statistic (E.map_111 (j + 1)) - h.finite_model_statistic (E.map_111 j) - Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence -
        c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤
      h.finite_model_statistic ((E.exi_113 ((Q : L), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) := by
  obtain ⟨continuous_dbar_norm_sq_sum, h_loc_5487, height_ratio_le⟩ := GaloisTower.rank_log_height_le h
  obtain ⟨extension_set_of_finset, extension_size_le, hnorm⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  have h_ne_zero_543 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  refine ⟨Real.log extension_set_of_finset + 8 + 4 * continuous_dbar_norm_sq_sum, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.uniform_polynomial_criterion ((Q : L), 1) := ArithmeticMeasure_12.uniform_polynomial_criterion_nat h E hg hQ
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_le_1119 : 0 < extension_set_of_finset * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos h_lt_421 j)
  have hN : rational_matrix_height_bound (derivation_frame_base_change h.b (toF (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (extension_set_of_finset * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => monomial_row_norm_le hQ j u i)
  have hvol := h.toExt.finite_model_map_estimate (E.map_111 (j + 1)) (generated_sublattice_of_weight_parity h E (j + 1)) _ h_le_1119 hN
  rw [to_field_binary_monomial_row_nat_cast_one, GaloisEmbeddings.linear_form_transform h E hp j, ← binary_monomial_row_map h E hp j] at hvol
  have exists_det_difference_representation := height_ratio_le (E.map_111 j) (generated_sublattice_of_weight_parity h E j) hQ
  have h_loc_6126 := GaloisAction_1.product_rank_difference_bound h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := adjoint_generation_succ h E hp j
  have h3 := diagonal_degree_ratio_bound h E (j + 1)
  have h4 := degree_filtration_add_adjoint h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have h_loc_2751 := congrArg (Real.log Q * ·) h4
  have h_le_5243 : Real.log (extension_set_of_finset * (Q : ℝ) ^ j) = Real.log extension_set_of_finset + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos h_lt_421 j).ne', Real.log_pow]
  rw [h_le_5243, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 h_loc_2751
  have hρ : E.lie_representation_of_adjoint_generation (j + 1) ≤ 1 := by rw [← hlg]; exact rank_ratio_le_one h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.arithmetic_compatibility_of_three_comparisons : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by nlinarith
  have h_le_6806 : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_le_3817 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h_le_7570 : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := le_trans h_le_3817 h_le_6806
  set m : ℝ := (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have h_le_5656 : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 h_le_7570
  have h_le_684 : Real.log extension_set_of_finset * E.lie_representation_of_adjoint_generation (j + 1) ≤ Real.log extension_set_of_finset * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_543
  have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold scaled_observable_preserves_invariant_tensors
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have hlo_200 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl hlo_200 (by positivity)
  have h_le_6383 : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have h_le_7442 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have h_diff_61 : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm h_le_6383 h_le_7442 (by linarith)
  have h_loc_21565 : continuous_dbar_norm_sq_sum * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * continuous_dbar_norm_sq_sum * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have h_le_2954 : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have h_loc_2831 : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have h_lt_759 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 h_loc_2831
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have hlo_200 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc continuous_dbar_norm_sq_sum * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ continuous_dbar_norm_sq_sum * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 h_loc_5487) hl hlo_200 (by positivity)
      _ = 4 * continuous_dbar_norm_sq_sum * m * ℓ := by ring
  linarith

end GaloisConjugates_1
end com_125.Field
