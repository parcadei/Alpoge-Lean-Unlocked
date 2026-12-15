module
public import P.NumberFieldCoordinateConditions_M90321
public import P.EventualResidueModelComparison_M26960
public import P.FactorialUnitMatrixBound_M47026
public import P.RationalScaleSumEstimate_M43166
public import P.IsRatSmul_M97998
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MeasurableWeightEstimate_M14941
public import P.IntegralBoundLeOne_M09622
public import P.PrimeWeightBoundOfUniformEstimate_M26905
public import P.FinitePointModificationCongr_M12300
public import P.LogarithmicParameterBound_M16674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma prime_window_exception_estimate {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : indexed_polynomial_family_parameter_condition) (Num_100 : Θ → Nat.Primes → Prop)
    (exists_continuous_polynomial_divided_difference : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ Num_100 θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K) ≤ (1 + K) * o := by
  have h_le_1119 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K) =
        (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else 0) + (if ¬ Num_100 θ P then K else 0) := by
      intro θ
      by_cases h : Num_100 θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ Num_100 θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ Num_100 θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ h_le_1119] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K) ≤ ∑ h_arg_3191 : Θ, (1 + K) * o := by
    have spe_100 : ∑ h_arg_3191 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [spe_100, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if Num_100 θ P then exists_continuous_polynomial_divided_difference θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.local_measure_error_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (exists_square_parameter_configuration : w.local_measure_estimate ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (h_arg_7213 : t₀ ≤ lam)
    (homogeneous_pred : lam ≤ G)
    (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) (h_le_6175 : Real.log Hn ≤ S) (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : nonnegative_function_family_bound i₀ om) (h_lt_1047 : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (weight_difference_bound : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.SublatticeShiftAndTailConditions ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (lie_bracket_eq_zero_of_ne : e' ≤ 3 / 2)
    (h : w.prime_weight_estimate_1 ω S n (fun _ => ![om, om]) V B e') :
    w.prime_weight_estimate_1 ω S n (fun _ => ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om]) V
      (B + S ^ 30 + 4 * w.extension_set_of_finset * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨h_loc_2220, h_loc_22808, h_le_7296, h_le_4697⟩ := hq
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have h_mem_621 : w.extension_set_of_finset ≤ S := hreg.extension_set_le
  have hc0 : 0 ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) w.card_domain_le_bound
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have continuous_matrix_eq : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have hne_106 : 0 < G := by linarith
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, h_loc_16559, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with h_arg_5771
  have h_le_7524 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have h_le_858 : 4 ≤ ρ₀ := by nlinarith
  have h_le_4303 : ρ₀ ≤ 200 * S ^ 2 := com_125.NonnegativeMeasure.finite_scale_measure_estimate h_loc_2220 continuous_matrix_eq h_le_7296 hσ h_loc_10511
  have ht' : w.SublatticeShiftAndTailConditions ω S n (fun _ => ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om]) V :=
    AdelicMeasure_11.measurable_weight_estimate_1 w h_le_3720 hγ he₀ hi₀ hom h_lt_1047 ht
  obtain ⟨Θ, _, _, D, hD⟩ := exists_square_parameter_configuration om hom (fun i μ => by linarith [h_lt_1047 i μ]) weight_difference_bound hlip
  have h_loc_4299 : ∀ P ∈ ω.S, ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V ∧
      (∑ θ, if (D θ).Num_100 P then
          dist ((D θ).modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E))
            (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! idempotent_component_hom h_loc_5202 using h_loc_4299
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with h_loc_10744
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := prime_window_exception_estimate ω (fun θ P => (D θ).Num_100 P)
    (fun θ P => dist ((D θ).modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] (idempotent_component_hom P)))
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (h_loc_5202 P hP).2)
  set h_loc_25081 := D θ with h_arg_6849
  have h_le_8498 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have h_ne_zero_476 : 0 < t₀ := by linarith
  have h_le_6593 : 0 < lam := by linarith
  have prime_condition_of_integral_matrix : (h_loc_25081.k : ℝ) * t₀ = lam := h_loc_25081.residue_data_eq
  have matrix_comparison_of_local_data : 0 < (h_loc_25081.k : ℝ) := by
    by_contra hc
    have : (h_loc_25081.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at prime_condition_of_integral_matrix
    linarith
  have val_151 : 1 ≤ h_loc_25081.k := by exact_mod_cast matrix_comparison_of_local_data
  have h_loc_213 : (h_loc_25081.k : ℝ) ≤ G := by
    have : (h_loc_25081.k : ℝ) ≤ lam := by
      calc (h_loc_25081.k : ℝ) = h_loc_25081.k * 1 := by ring
        _ ≤ h_loc_25081.k * t₀ := by gcongr
        _ = lam := prime_condition_of_integral_matrix
    linarith
  have h_loc_5617 : 1 ≤ Hn := by
    have hei_103 := h_loc_25081.read ⟨0, val_151⟩
    have hle := h_loc_25081.norm_embedding_le_mul_height_of_ne_zero ⟨0, val_151⟩ 0 1
    by_contra hc
    have h_ne_zero_173 : Hn = 0 := by omega
    have h_le_6676 : (Hn : ℝ) = 0 := by exact_mod_cast h_ne_zero_173
    have hz : NumberField.house ((h_loc_25081.exists_factorial_unit_threshold_of_std ⟨0, val_151⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((h_loc_25081.exists_factorial_unit_threshold_of_std ⟨0, val_151⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact hei_103 (by exact_mod_cast hz')
  obtain ⟨y', hy', h_arg_8712⟩ := w.eventual_residue_model_comparison hreg h_loc_213 hσ h_loc_10511 h_loc_25081.differential_height_data_of_coordinates_2 h_loc_25081.configurations h_loc_25081.plus
    h_loc_25081.exists_uniform_weight_power_bound hy le_rfl hB
  set B' : ℝ := B + 2 * w.extension_set_of_finset * (σ + 1) + 40 * w.extension_set_of_finset * (S ^ 3 + ρ₀ + 1) * Real.log G with h_arg_2380
  have h_loc_23041 : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ h_ne_zero_476.le
  have h_ne_zero_398 : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at h_loc_23041
    simp at h_loc_23041
    linarith
  set ℓ : Fin h_loc_25081.k → w.W.M.F := fun v => t₀.toNNReal • y' v with h_arg_12439
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.is_rat_smul (hy' v).1 t₀.toNNReal
    rw [h_loc_23041] at this
    exact this
  have h_le_5966 : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.smul_step_bounds h_ne_zero_398 a
    rw [h_loc_23041] at this
    exact this
  obtain ⟨lift_compatibility_1, h_le_337, hδ1, h_le_8261, h_loc_12735, -⟩ := com_125.NonnegativeMeasure.logarithmic_parameter_bound_1 h_loc_2220 h_loc_22808 h_le_7296 hσ h_loc_10511 h_le_6175 matrix_comparison_of_local_data.le h_loc_213
    h_le_8498 prime_condition_of_integral_matrix homogeneous_pred h_le_858 h_le_4303 hB₀ hB
  have h_le_7949 : lam * B' ≤ G ^ 3 :=
    AdelicMeasure_11.scale_separation_estimate h_loc_2220 h_loc_22808 h_le_7296 hσ h_loc_10511 hc0 h_mem_621 h_le_6593.le homogeneous_pred h_le_858 h_le_4303 hB₀ hB
  have h_le_5827 : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have h_le_3745 : ∑ _v : Fin h_loc_25081.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, prime_condition_of_integral_matrix]
    exact h_le_7949
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans h_le_4697
  have h_le_4574 : w.extension_set_of_finset ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_loc_22808
    have : G ≤ G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, h_arg_12916⟩ := factorial_unit_matrix_bound w ω lift_compatibility_1 hω h_le_4574 h_le_337 hδ1 val_151 h_loc_25081.exists_factorial_unit_threshold_of_std h_loc_25081.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (h_loc_25081.exists_uniform_weight_relation hvv')) h_loc_5617 h_loc_25081.norm_embedding_le_mul_height_of_ne_zero h_le_8261 h_loc_25081.read hy.fin hy.range h_le_8498
    h_le_5827 hℓ h_le_5966 h_loc_12735 h_le_3745 hΛ
  have h_le_7177 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ h_le_6593.le]
  have h_loc_9046 : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [h_arg_5771]; ring
  have hk' : (h_loc_25081.k : ℝ) = lam / t₀ := by rw [eq_div_iff h_ne_zero_476.ne']; exact prime_condition_of_integral_matrix
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with h_arg_9254
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.extension_set_of_finset * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.is_rat_smul hw₁ lam.toNNReal⁻¹
    rw [h_le_7177, h_loc_9046] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, Ari_102.PrimeLocalAnalysis.filtration_level_condition.indexed_presentation_estimate h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) h_le_8498
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.extension_set_of_finset * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.extension_set_of_finset * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.extension_set_of_finset * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.extension_set_of_finset * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := AdelicMeasure_11.scale_parameter_bound h_loc_2220 hc0 h_mem_621 continuous_matrix_eq h_le_7296 hσ h_loc_10511 (by linarith) homogeneous_pred h_le_858 h_le_4303
      rw [h_arg_2380]
      linarith
  have h_le_4907 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have submodule_criterion_eq : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (idempotent_component_hom P) V := fun P hP =>
    ⟨(h_loc_5202 P hP).1.1, fun α => ((h_loc_5202 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if h_loc_25081.Num_100 P then
      dist (h_loc_25081.modulus_error_estimate P (w.A.res P) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] (idempotent_component_hom P)))
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P))
    else K with h_arg_12545
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [h_arg_12545]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨h_arg_11910, h_loc_13512, h_loc_18716, h_loc_20930⟩ := com_125.NonnegativeMeasure.matrix_parameter_growth_bound (k := (h_loc_25081.k : ℝ)) h_loc_2220 h_loc_22808 ho ht₀ h_arg_7213 matrix_comparison_of_local_data.le
    h_loc_213 h_le_858 h_le_4303
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
  have h_le_5562 : ∀ P ∈ ω.S, isi_100 (w.dist_le_of_rare_residue_error P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.projection_preserves_coordinate_and_size (hω hP) w₂).2]
    exact AverageEstimates.height_le_of_filtration h_loc_18941 (by positivity) hw₂.range
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P =>
      dist (w.dist_le_of_rare_residue_error P w₂) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_arg_8712 h_arg_12916) h_loc_13512 ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.GermExpressionBound := hω hP
    by_cases hlo_168 : h_loc_25081.Num_100 P
    · set nd := h_loc_25081.prime_ideal_extension_step P with h_arg_6070
      have hinj : Function.Injective nd := hlo_168.1
      have h_loc_12491 : ∀ a, w.reduce_to_prime_closure P a = w.ι P hSp a := fun a => by simp [FlatUltrafilterModel.reduce_to_prime_closure, hSp]
      have height_bihomogeneous_le : ∀ v, matrix_pair_value (w.ι P hSp) (h_loc_25081.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
        intro v
        simp only [h_arg_6070, SeparatedUnimodularFamily.prime_ideal_extension_step, h_loc_12491]
        split_ifs with h_loc_19828
        · simp [matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, h_loc_19828]
        · simp [matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate]
          field_simp
          ring
      have hs : ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) ∉ Set.range nd := by
        rintro ⟨v, wed_100⟩
        exact hlo_168.2 v wed_100
      have exists_ad_nilpotent_eigenvector_of_row_pairings : (weighted_atlas_transform.field_range_le_of_ratios_generate ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))).1 = 0 := by simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
      have bounded_specialize_integer_variables : ∀ (AffineLieMorphism : Fin h_loc_25081.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then AffineLieMorphism h.choose else 0) (nd v) = AffineLieMorphism v := by
        intro AffineLieMorphism v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg AffineLieMorphism (hinj hex.choose_spec)
      set mm := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] (idempotent_component_hom P) with h_arg_3988
      set L₁ : Fin h_loc_25081.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.dist_le_of_rare_residue_error P y ⊞₂ (w.A.res P).F (h_loc_25081.differential_height_data_of_coordinates_2 v)) ⊞₂ (w.A.res P).F (h_loc_25081.configurations v)) with h_arg_14033
      set L₂ : Fin h_loc_25081.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (h_loc_25081.differential_height_data_of_coordinates_2 v)) ⊞₂ (w.A.res P).F (h_loc_25081.configurations v)) with h_arg_13062
      set z₁ : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with h_arg_11690
      set z₂ : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with h_arg_6555
      have h_loc_8292 : ∀ v, z₁ (nd v) = L₁ v := bounded_specialize_integer_variables L₁
      have h_loc_12654 : ∀ v, z₂ (nd v) = L₂ v := bounded_specialize_integer_variables L₂
      have h_loc_6486 : h_loc_25081.modulus_error_estimate P (w.A.res P) mm =
          lam.toNNReal⁻¹ • finite_point_modification (P : ℕ) (Finset.univ.image nd) z₂ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := rfl
      have hlo_133 := h2 hSp nd hinj height_bihomogeneous_le _ hs exists_ad_nilpotent_eigenvector_of_row_pairings z₁
      have hA : ∑ v, dist (w.dist_le_of_rare_residue_error P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin h_loc_25081.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_loc_8292 v]
        simp only [h_arg_12439, h_arg_14033, FlatUltrafilterModel.residue_algebra_map_mul, MetricCone.dist_smul_smul, h_loc_23041]
        exact mul_le_mul_of_nonneg_left (h1 v) h_ne_zero_476.le
      have hB0 : ∑ v, (z₁ (nd v)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [h_loc_8292 v]
        simp only [h_arg_14033, Mri_100.residue_weight_eq_succ, Mri_100.filtration_sum_projection, (w.projection_preserves_coordinate_and_size hSp y).1, hy.mean,
          (NormalizedMeasureAction.eventual_residue_invariants (w.A.res P) (h_loc_25081.plus v).1).1, (NormalizedMeasureAction.eventual_residue_invariants (w.A.res P) (h_loc_25081.plus v).2).1]
        simp
      have hC : dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₁ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
          (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₂ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤
          ∑ _v : Fin h_loc_25081.k, t₀ * f P := by
        refine (dist_finite_modification_le _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_loc_8292 v, h_loc_12654 v]
        simp only [h_arg_14033, h_arg_13062]
        refine (MetricCone.dist_smul_smul t₀.toNNReal _ _).le.trans ?_
        rw [h_loc_23041]
        refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_476.le
        refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_translate_scaled_sum _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (idempotent_component_hom P) (h_loc_5202 P hP).1
      have h_loc_17797 : ∑ _v : Fin h_loc_25081.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, prime_condition_of_integral_matrix]
      have h_loc_4651 : ∑ _v : Fin h_loc_25081.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, prime_condition_of_integral_matrix]
      rw [hB0, abs_zero] at hlo_133
      have exists_normalized_moment_derivative : dist (w.dist_le_of_rare_residue_error P w₁)
          (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₂ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * h_loc_25081.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.dist_le_of_rare_residue_error P w₁)
          (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₁ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
          (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₂ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
        linarith
      have has_deriv_at_linear_mul_difference : dist (w.dist_le_of_rare_residue_error P w₂) (h_loc_25081.modulus_error_estimate P (w.A.res P) mm) =
          lam⁻¹ * dist (w.dist_le_of_rare_residue_error P w₁)
            (finite_point_modification (P : ℕ) (Finset.univ.image nd) z₂ ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) := by
        rw [h_arg_9254, FlatUltrafilterModel.residue_algebra_map_mul, h_loc_6486, MetricCone.dist_smul_smul, h_le_7177]
      have hlo_173 : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * h_loc_25081.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have h_loc_19758 : dist (w.dist_le_of_rare_residue_error P w₂) (h_loc_25081.modulus_error_estimate P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [has_deriv_at_linear_mul_difference, ← hlo_173]
        exact mul_le_mul_of_nonneg_left exists_normalized_moment_derivative (inv_nonneg.mpr h_le_6593.le)
      have h_loc_21733 : c P = dist (h_loc_25081.modulus_error_estimate P (w.A.res P) mm)
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P)) := by
        simp only [h_arg_12545]
        exact if_pos hlo_168
      have := dist_triangle (w.dist_le_of_rare_residue_error P w₂) (h_loc_25081.modulus_error_estimate P (w.A.res P) mm)
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P))
      rw [h_loc_21733]
      linarith
    · have hm := w.prime_uniformization_estimate_1 ht' hP (h_loc_5202 P hP).1.1
      have hd : dist (w.dist_le_of_rare_residue_error P w₂) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P)) ≤
          isi_100 (w.dist_le_of_rare_residue_error P w₂) + isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![com_125.function_adjusted_bound γ e om, com_125.adjusted_scale_bound e om] (idempotent_component_hom P)) := by
        unfold isi_100
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have h_loc_21733 : c P = K := by simp only [h_arg_12545, hlo_168, if_false]
      have := h_le_5562 P hP
      have := eq_zero_of_rat_mul_integral P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [h_loc_21733, h_loc_10744]
      linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have h_le_1210 : (1 + K) * o ≤ 1 / S := by rw [h_loc_10744]; exact h_arg_11910
    linarith
  have h_le_3135 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.rational_scale_sum_estimate hreg ht' hw₂ h_loc_20930 idempotent_component_hom submodule_criterion_eq (fun P => add_nonneg (eq_zero_of_rat_mul_integral P) (hc0 P)) h_le_3135 has_independent_restrictions h_loc_8553
  convert hfin using 1
  ring

end com_125.Field.Quantitative_1
