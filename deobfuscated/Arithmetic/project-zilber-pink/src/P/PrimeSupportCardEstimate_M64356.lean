module
public import P.GaloisScaleData_M64671
import P.SupportLowerUpperBounds_M78575
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.PrimePowerBoundsEq_M87313
import P.EventuallyAndOfFieldExtensions_M51302
import P.HomogeneousSpanEqCoreRelation_M00286

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

private theorem prime_support_card_estimate {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {pair_indexed_matrix T h_le_7469 : ℝ}
    (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (h_loc_23980 : 1 < h_le_7469 → n * Real.log h_le_7469 ≤ T) (hT : 0 ≤ T) (h_le_3142 : 0 ≤ pair_indexed_matrix) :
    0 ≤ family_scale n b ∧ √(family_scale n b) ≤ pair_indexed_matrix * T := by
  classical
  have h_loc_5629 : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ family_scale n b := by
    unfold family_scale profile_comparison
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => h_loc_5629 α m
  refine ⟨hnn, ?_⟩
  have h_le_5528 : 0 ≤ pair_indexed_matrix * T := mul_nonneg h_le_3142 hT
  rw [← Real.sqrt_sq h_le_5528]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt h_le_7469 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : family_scale n b = 0 := by
      unfold family_scale profile_comparison
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log h_le_7469 := Real.log_nonneg hlo.le
    have h_loc_4259 : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 h_le_7469) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 h_le_7469) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => pair_indexed_matrix ^ 2 * (Set.Ioo 1 h_le_7469).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 h_loc_4259).restrict).const_mul _
    have h_loc_15625 : ∫ μ in Set.Ioi (0 : ℝ), pair_indexed_matrix ^ 2 * (Set.Ioo 1 h_le_7469).indicator (fun x => x⁻¹) μ =
        pair_indexed_matrix ^ 2 * Real.log h_le_7469 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) h_le_7469 ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ pair_indexed_matrix ^ 2 * Real.log h_le_7469 := by
      intro α m
      rw [← h_loc_15625]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 h_le_7469
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := weight_le α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ pair_indexed_matrix ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have analytic_polynomial_condition_of_special_linear : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, analytic_polynomial_condition_of_special_linear]
    have four_mul_sq_le_size : 0 ≤ (n : ℝ) * Real.log h_le_7469 := mul_nonneg (Nat.cast_nonneg _) hL
    calc family_scale n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, pair_indexed_matrix ^ 2 * Real.log h_le_7469 := by
          unfold family_scale profile_comparison
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (pair_indexed_matrix ^ 2 * ((n : ℝ) * Real.log h_le_7469)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (pair_indexed_matrix ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (h_loc_23980 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) four_mul_sq_le_size) hT
      _ = (pair_indexed_matrix * T) ^ 2 := by ring


private theorem card_galois_row_indices_le (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

theorem galois_family_size_bounds (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) :
    0 ≤ family_scale n b ∧ √(family_scale n b) ≤ pair_indexed_matrix * T ∧ ∀ v, isi_100 (D.z v) ≤ √(family_scale n b) + e₁ := by
  classical
  have hT := hI.hT
  have h_loc_8869 := card_galois_row_indices_le hI
  obtain ⟨P₀, h_arg_10824, -⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω
    (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := prime_support_card_estimate hI.weight_le hI.hsupp h_loc_8869 (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.prime_lower_bound P₀ h_arg_10824)) (Nat.cast_nonneg n))
    (hI.hn P₀ h_arg_10824)) (by linarith only [hT]) (by linarith only [hI.hundred_le_matrix_index])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have congruent_one_pow : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, h_loc_14536, h_arg_6992, h_arg_7675⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (hI.outside_exceptional_primes v) hI.residue_injective_outside_exception) congruent_one_pow
  obtain ⟨E, hE⟩ := hI.exists_residue_coordinates P h_loc_14536
  have hd := h_arg_6992 E hE
  have h_mem_368 : P ∈ w.GermExpressionBound := hI.hω h_loc_14536
  have hr : isi_100 (w.dist_le_of_rare_residue_error P (D.z v)) = isi_100 (D.z v) := (w.projection_preserves_coordinate_and_size h_mem_368 (D.z v)).2
  set X := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have h_loc_22134 : isi_100 X ≤ √(family_scale n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h_le_5527 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_22791
      have h_le_2560 : N.card = k := by
        rw [h_loc_22791, Finset.card_image_of_injective _ (fun x y h => h_arg_7675 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have h_loc_20540 : OnePoint.infty ∉ N := by
        simp [h_loc_22791]
      have h_exists_44 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_loc_14536)⟩
      have hij : ((none, scaled_pair_sum) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), scaled_pair_sum) := by simp
      have hwb := support_lower_upper_bounds (w.sys P h7) b N w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536) hij h_loc_8869
        hI.hb hI.weight_le h_exists_44 hI.hint h_loc_20540 (by rw [h_le_2560]; exact hI.hk) (by rw [h_le_2560]; exact hI.weight_difference_bound)
        (by linarith only [hI.hundred_le_matrix_index]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(prime_power_bounds_eq w.exists_int_of_linear_tests b hI.hb h_exists_44).1] at h2
      have h_loc_13280 : X = (w.core P).exi_102 (residue_pair_measure_1 (w.sys P h7) n b E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v)) := by
        rw [hX, FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h7]
        rfl
      rw [h_loc_13280]
      refine le_of_eq (((w.core P).preserves_pairing_and_invariant _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (matrix_norm_nonneg _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
        exact finset_sum_character_eq_zero fun α _ => by simp [com_125.FlatUltrafilterModel.con_100, h7]
      rw [h0]
      exact (show isi_100 _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc isi_100 (D.z v) = isi_100 (w.dist_le_of_rare_residue_error P (D.z v)) := hr.symm
    _ ≤ dist (w.dist_le_of_rare_residue_error P (D.z v)) X + isi_100 X := dist_triangle _ _ _
    _ ≤ e₁ + √(family_scale n b) := add_le_add hd h_loc_22134
    _ = √(family_scale n b) + e₁ := add_comm _ _

end com_125.Field.Quantitative_1
