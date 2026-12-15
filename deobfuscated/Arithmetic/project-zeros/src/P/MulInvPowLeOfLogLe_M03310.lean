module

public import P.BaseChangeResidueDistance_M12002
public import P.WeightedSumOnCountFibre_M75290
public import P.ResidueDistanceBilinearForm_M36043

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PlaceDistribution_1

theorem mul_inv_pow_le_of_log_le {Z x : ℝ} (int_109 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff : 0 < Z := lt_of_lt_of_le one_pos int_109
  have hp : 0 < Z ^ κ := pow_pos h_diff κ
  have hq : 0 < Z ^ j := pow_pos h_diff j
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

def mat_100 {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem restricted_weight_le_one {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : mat_100 w A ≤ 1 := by
  intro j
  unfold mat_100
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem single_one_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem restricted_weight_zero_of_not_mem {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : mat_100 w A k = 0 := by
  simp [mat_100, hk]

theorem auxiliary_bounds_base_change {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) A = F.ExtendedAuxiliaryPolynomialBounds (mat_100 w A) := by
  unfold frame_relation_condition.weighted_sum_on_count_fibre ArithmeticMeasureIndices.ExtendedAuxiliaryPolynomialBounds mat_100
  congr 1
  funext j
  split_ifs <;> simp

end PlaceDistribution_1

theorem weighted_sum_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.common_zero_iff_of_span_eq ^ 2 - (E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (F.ExtendedAuxiliaryPolynomialBounds w) (F.ExtendedAuxiliaryPolynomialBounds w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := base_change_residue_distance hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := integral_base_change_identity (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have int_109 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have first_period_eq : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.arithmetic_analytic_parametrization_base_change i) := by
    intro i j hij
    have h := (h₁ E number_field_polynomial_4 F hM (Pi.single i 1) j (PlaceDistribution_1.single_one_le_one i)
      (by simp [hij.symm])).2
    rwa [F.auxiliary_bounds_single] at h
  have height_bihomogeneous_le : ∀ j : Fin F.M, (w j : ℝ) * F.common_zero_iff_of_span_eq ^ 2 - F.M * e ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds w) := by
    intro j
    have hsum := frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ (fun i => w i • F.arithmetic_analytic_parametrization_base_change i) (F.arithmetic_analytic_parametrization_base_change j)
    have h_loc_5629 : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.common_zero_iff_of_span_eq ^ 2 else 0) - e ≤ matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change j) (w i • F.arithmetic_analytic_parametrization_base_change i) := by
      intro i
      rw [matrix_family_bilinear_form_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, pairing_self_eq_norm_sq, h₂ E double_block_equiv_1 F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have h_loc_11356 : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_loc_5629 i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ (fun j => w' j • F.arithmetic_analytic_parametrization_base_change j) (F.ExtendedAuxiliaryPolynomialBounds w)
  have h_le_3595 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.common_zero_iff_of_span_eq ^ 2 - F.M * e ≤ matrix_family_bilinear_form (F.ExtendedAuxiliaryPolynomialBounds w) (w' j • F.arithmetic_analytic_parametrization_base_change j) := by
    intro j
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm]
    have h_loc_4901 : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have h_ne_zero_566 : (0 : ℝ) ≤ w' j := (w' j).2
    have := height_bihomogeneous_le j
    have h_le_2281 : 0 ≤ (F.M : ℝ) * e := mul_nonneg first_period_eq he0
    nlinarith
  have det_eq_weight_two_minor := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_le_3595 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at det_eq_weight_two_minor
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (PlaceDistribution_1.mul_inv_pow_le_of_log_le (by linarith) hM (k + κ)) first_period_eq).trans
      (PlaceDistribution_1.mul_inv_pow_le_of_log_le (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.common_zero_iff_of_span_eq ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.common_zero_iff_of_span_eq ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ matrix_family_bilinear_form (F.ExtendedAuxiliaryPolynomialBounds w) (F.ExtendedAuxiliaryPolynomialBounds w') := det_eq_weight_two_minor.trans hcol

theorem weighted_square_sum_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → isi_100 (F.ExtendedAuxiliaryPolynomialBounds w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.common_zero_iff_of_span_eq ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := base_change_residue_distance hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := integral_base_change_identity (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have int_109 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have first_period_eq : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : isi_100 (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.common_zero_iff_of_span_eq ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine frame_relation_condition.weighted_fibre_sum_insert Finset.univ (fun A => isi_100 (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.common_zero_iff_of_span_eq ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [frame_relation_condition.count_fibre_empty]
    · intro A k' _ _ h_loc_24641 local_valuation_transfer_of_variable_family hQ
      show isi_100 (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.common_zero_iff_of_span_eq ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [local_valuation_transfer_of_variable_family _ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j), norm_add_sq_1, Finset.sum_insert h_loc_24641, Finset.card_insert_of_notMem h_loc_24641,
        gauss_valuation_smul, h₂ E double_block_equiv_1 F k', bilinear_form_smul_left, PlaceDistribution_1.auxiliary_bounds_base_change]
      have ho := (h₁ E number_field_polynomial_4 F hM (PlaceDistribution_1.mat_100 w A) k' (PlaceDistribution_1.restricted_weight_le_one hw A)
        (PlaceDistribution_1.restricted_weight_zero_of_not_mem w h_loc_24641)).1
      have hr := ArithmeticOrbit.residue_distance_bilinear_form E.S (F.arithmetic_analytic_parametrization_base_change k') (F.ExtendedAuxiliaryPolynomialBounds (PlaceDistribution_1.mat_100 w A))
      rw [PlaceDistribution_1.auxiliary_bounds_base_change] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_loc_9534 : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change k') (F.ExtendedAuxiliaryPolynomialBounds (PlaceDistribution_1.mat_100 w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [frame_relation_condition.weighted_sum_on_self] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := PlaceDistribution_1.mul_inv_pow_le_of_log_le (by linarith) hM (k + 1)
    have h2 := PlaceDistribution_1.twice_inv_pow_succ_le int_109 k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem auxiliary_polynomial_weighted_sum_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w)) (prime_power_fiber_scaling_finset_sum Finset.univ fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := base_change_residue_distance hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have int_109 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have exc_101 : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have first_period_eq : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.dist_le_of_rare_residue_error (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) Finset.univ))
      (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine frame_relation_condition.weighted_fibre_sum_insert Finset.univ (fun A => dist (E.S.dist_le_of_rare_residue_error (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) A))
      (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.dist_le_of_rare_residue_error 0 = 0 := by
        have h0 := EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul E.S 0 0
        simpa using h0
      simp [frame_relation_condition.count_fibre_empty, hr0]
    · intro A k' _ _ h_loc_24641 local_valuation_transfer_of_variable_family hQ
      show dist (E.S.dist_le_of_rare_residue_error (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j) (insert k' A)))
        (frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [local_valuation_transfer_of_variable_family _ (fun j => w j • F.arithmetic_analytic_parametrization_base_change j), local_valuation_transfer_of_variable_family _ (fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)), Finset.card_insert_of_notMem h_loc_24641]
      rw [PlaceDistribution_1.auxiliary_bounds_base_change] at hQ ⊢
      set P := F.ExtendedAuxiliaryPolynomialBounds (PlaceDistribution_1.mat_100 w A)
      set Q := frame_relation_condition.weighted_sum_on_count_fibre Finset.univ (fun j => w j • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change j)) A
      have ho := (h₁ E hE F hM (PlaceDistribution_1.mat_100 w A) k' (PlaceDistribution_1.restricted_weight_le_one hw A)
        (PlaceDistribution_1.restricted_weight_zero_of_not_mem w h_loc_24641))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_loc_9534 : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S (w k' • F.arithmetic_analytic_parametrization_base_change k') P
      rw [EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul, bilinear_form_smul_left, bilinear_form_smul_left] at hsq
      have exists_normalized_moment_derivative : dist (E.S.dist_le_of_rare_residue_error (w k' • F.arithmetic_analytic_parametrization_base_change k' ⊞₂ P)) (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k') ⊞₂ E.S.dist_le_of_rare_residue_error P) ≤ 2 * t := by
        have has_matrix_derivative_at_ratio := dist_nonneg (x := E.S.dist_le_of_rare_residue_error (w k' • F.arithmetic_analytic_parametrization_base_change k' ⊞₂ P)) (y := w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k') ⊞₂ E.S.dist_le_of_rare_residue_error P)
        have hb : dist (E.S.dist_le_of_rare_residue_error (w k' • F.arithmetic_analytic_parametrization_base_change k' ⊞₂ P)) (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k') ⊞₂ E.S.dist_le_of_rare_residue_error P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k')) (E.S.dist_le_of_rare_residue_error P) - (w k') * matrix_family_bilinear_form (F.arithmetic_analytic_parametrization_base_change k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have has_deriv_at_linear_mul_difference := dist_translate_scaled_sum (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k')) (E.S.dist_le_of_rare_residue_error P) (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k')) Q
      rw [dist_self, zero_add] at has_deriv_at_linear_mul_difference
      have := dist_triangle (E.S.dist_le_of_rare_residue_error (w k' • F.arithmetic_analytic_parametrization_base_change k' ⊞₂ P)) (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k') ⊞₂ E.S.dist_le_of_rare_residue_error P)
        (w k' • E.S.dist_le_of_rare_residue_error (F.arithmetic_analytic_parametrization_base_change k') ⊞₂ Q)
      push_cast
      linarith
  rw [frame_relation_condition.weighted_sum_on_self, frame_relation_condition.weighted_sum_on_self, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := PlaceDistribution_1.mul_inv_pow_le_of_log_le (by linarith) hM (k + 1)
    have h2 := PlaceDistribution_1.twice_inv_pow_succ_le int_109 k
    nlinarith
  exact key.trans hnum

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
