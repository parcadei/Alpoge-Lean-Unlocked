module
public import P.FiniteMeasureScaleBounds_M03453
public import P.WeightedSumSqLe_M29159
public import P.PrimeMeasureLogBound_M32921

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def finite_measure_log_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            isi_100 ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ^ 2 ≤ isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 + C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)

theorem finite_measure_log_condition_holds : finite_measure_log_condition := by
  obtain ⟨reduction_fiber_set, hU⟩ := ModularIntegralBounds.residue_card_bound
  obtain ⟨c, intermediate_field_matrix_condition_8, hL⟩ := MeasuredSetChoice.exists_uniform_modular_log_constants
  refine ⟨c, max reduction_fiber_set 0 + max intermediate_field_matrix_condition_8 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 J ζ hζ
    v B' Z h_mem_481
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.exists_small_power_specialization.1)
  have hq : sc.T ^ intermediate_field_matrix_condition_8 * measure_index_size ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le pol_110 (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _))))
    (Nat.cast_nonneg _)) h3
  have int_109 : siegel_uniformization_1 Z := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h_mem_481
  have height_linear_forms_le := hU hR.env.exists_small_power_specialization hR.env.step_bound ζ hζ (some (projective_residue_finset v)) Z int_109
  have hei_109 := hL hN hR h1 h2 hq h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 J v B' Z h_mem_481
  have he : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by positivity
  have h_loc_19445 : reduction_fiber_set * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)) ≤
      max reduction_fiber_set 0 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have intermediate_field_matrix_2 : intermediate_field_matrix_condition_8 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)) ≤
      max intermediate_field_matrix_condition_8 0 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  nlinarith [height_linear_forms_le, hei_109, h_loc_19445, intermediate_field_matrix_2]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4
