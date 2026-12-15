module

public import P.DisjointAverageNormDistBounds_M85473
public import P.WeightedSumOnCountFibre_M75290
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.EvaluationConditionSmul_M42866
public import P.BaseChangeResidueDistance_M12002
public import P.MulInvPowLeOfLogLe_M03310
public import P.ResidueErrorProjectionEq_M58109

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticIntegration_5

theorem mul_inv_pow_le_of_log_le {Z x : ℝ} (int_109 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff : 0 < Z := lt_of_lt_of_le one_pos int_109
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_diff _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem twice_inv_pow_succ_le {Z : ℝ} (int_109 : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_diff j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_diff]; exact int_109
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def algebraic_independent_of_adjoin_eq_top {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem finite_density_le_one {M : ℕ} (A : Finset (Fin M)) : algebraic_independent_of_adjoin_eq_top A ≤ 1 := by
  intro j
  unfold algebraic_independent_of_adjoin_eq_top
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem single_one_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem auxiliary_bounds_base_change {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (A : Finset (Fin F.M)) :
    frame_relation_condition.weighted_sum_on_count_fibre Finset.univ F.arithmetic_analytic_parametrization_base_change A = F.ExtendedAuxiliaryPolynomialBounds (algebraic_independent_of_adjoin_eq_top A) := by
  unfold frame_relation_condition.weighted_sum_on_count_fibre ArithmeticMeasureIndices.ExtendedAuxiliaryPolynomialBounds algebraic_independent_of_adjoin_eq_top
  congr 1
  funext j
  split_ifs <;> simp

theorem sum_inv_card_sq_mul {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem sum_single_mul_inv_card {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end ArithmeticIntegration_5

theorem base_change_sum_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.compact_chart_density_gluing n = 0 → dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.arithmetic_analytic_parametrization_base_change j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := residue_bilinear_form_error_bound (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := base_change_residue_distance hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := exists_auxiliary_polynomial_with_height_bound (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n form_nonneg_of_mem hnd => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have specialize_rename_eq_aeval : E.AffineRelationSystem c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have int_109 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have first_period_eq : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.beta_condition.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have h_loc_135 : dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ map_zeta_ratio (Nat.le_succ κ)) (E.A).2)
  have analytic_polynomial_condition_of_special_linear : E.S.b 0 n = 0 := by
    have e := E.S.exists_alg_closed_valuation_extension.bound_smul 0 0 (0 : E.w.W.M.F) n
    rw [MetricCone.smul_zero_1, Mri_100.scalar_action_zero, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.arithmetic_analytic_parametrization_base_change j) n ≤
      E.S.b (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ F.arithmetic_analytic_parametrization_base_change Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine frame_relation_condition.weighted_fibre_sum_insert Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.arithmetic_analytic_parametrization_base_change j) n ≤
      E.S.b (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ F.arithmetic_analytic_parametrization_base_change A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [frame_relation_condition.count_fibre_empty, analytic_polynomial_condition_of_special_linear]
    · intro A k₀ _ _ h_loc_24641 local_valuation_transfer_of_variable_family hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.arithmetic_analytic_parametrization_base_change j) n ≤
        E.S.b (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ F.arithmetic_analytic_parametrization_base_change (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [local_valuation_transfer_of_variable_family _ F.arithmetic_analytic_parametrization_base_change, Finset.sum_insert h_loc_24641, Finset.card_insert_of_notMem h_loc_24641, ArithmeticIntegration_5.auxiliary_bounds_base_change]
      rw [ArithmeticIntegration_5.auxiliary_bounds_base_change] at hQ
      obtain ⟨-, h_loc_22616, h_loc_7254⟩ := h₃ E specialize_rename_eq_aeval F hM (Pi.single k₀ 1) (ArithmeticIntegration_5.single_one_le_one k₀)
      rw [F.auxiliary_bounds_single] at h_loc_22616 h_loc_7254
      obtain ⟨-, h_le_1494, hme_111⟩ := h₃ E specialize_rename_eq_aeval F hM (ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top A) (ArithmeticIntegration_5.finite_density_le_one A)
      have ho := h₂ E double_block_equiv_1 F hM (ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top A) k₀ (ArithmeticIntegration_5.finite_density_le_one A) (by simp [ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top, h_loc_24641])
      have h_loc_10644 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k₀)) (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds (ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top A))) - matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change k₀) (F.ExtendedAuxiliaryPolynomialBounds (ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := ArithmeticIntegration_5.twice_inv_pow_succ_le int_109 k'
        linarith [ho.1, ho.2]
      have hs := h₁ E number_field_polynomial_4 (F.arithmetic_analytic_parametrization_base_change k₀) (F.ExtendedAuxiliaryPolynomialBounds (ArithmeticIntegration_5.algebraic_independent_of_adjoin_eq_top A)) n h_loc_22616 h_le_1494 h_loc_7254 hme_111 h_loc_10644 form_nonneg_of_mem h_loc_135
      push_cast
      linarith
  rw [frame_relation_condition.weighted_sum_on_self, Finset.card_univ, Fintype.card_fin] at key
  have hC : prime_power_fiber_scaling_finset_sum Finset.univ F.arithmetic_analytic_parametrization_base_change = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ArithmeticIntegration_5.mul_inv_pow_le_of_log_le map_zeta_ratio hM k) hβ
  linarith

theorem dist_filtered_coefficients_sq_le (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions ^ 2 ≤ F.measure_scale_1 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := weighted_square_sum_bound hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := weighted_sum_lower_bound hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := integral_base_change_identity (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have specialize_rename_eq_aeval : E.AffineRelationSystem c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have int_109 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hn := h₁ E number_field_polynomial_4 F hM _ ArithmeticIntegration_5.inv_le_one'
  rw [F.auxiliary_bounds_const_inv, ArithmeticIntegration_5.sum_inv_card_sq_mul] at hn
  have hi := h₂ E double_block_equiv_1 F hM (Pi.single j 1) _ (ArithmeticIntegration_5.single_one_le_one j) ArithmeticIntegration_5.inv_le_one'
  rw [F.auxiliary_bounds_single, F.auxiliary_bounds_const_inv, ArithmeticIntegration_5.sum_single_mul_inv_card] at hi
  have hd := dist_sq_eq_symm_integral (F.arithmetic_analytic_parametrization_base_change j) F.FilteredCoefficientConditions
  rw [h₃ E specialize_rename_eq_aeval F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := ArithmeticIntegration_5.twice_inv_pow_succ_le int_109 (k + 1)
    have b := ArithmeticIntegration_5.twice_inv_pow_succ_le int_109 k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.measure_scale_1 = F.common_zero_iff_of_span_eq ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have height_ratio_le : F.common_zero_iff_of_span_eq ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.common_zero_iff_of_span_eq ^ 2 := by rw [div_eq_inv_mul]
  rw [height_ratio_le] at hn
  nlinarith

theorem square_le_average_add_error (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      isi_100 F.FilteredCoefficientConditions ^ 2 ≤ F.common_zero_iff_of_span_eq ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := weighted_square_sum_bound hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ ArithmeticIntegration_5.inv_le_one'
  rwa [F.auxiliary_bounds_const_inv, ArithmeticIntegration_5.sum_inv_card_sq_mul] at hn

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
