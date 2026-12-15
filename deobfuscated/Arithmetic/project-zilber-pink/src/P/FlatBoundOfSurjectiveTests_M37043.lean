module
public import P.ExtendCoordinateFamily_M91243
public import P.RelativeDifferentialPointData_M26888
public import P.GaloisNumberFieldCondition_M71675
public import P.UltrascaleBallFiniteFamilyBound_M09048
public import P.UltrascaleBallResidueEstimate_M93504
public import P.UniformizationCoordinateBound_M17762
public import P.UltrascaleBallFamilyEstimate_M41407
public import P.FiltrationPairCompatible_M37892
public import P.ExistsBallDataThreshold_M18485
public import P.FiltrationWeightedCondition_M41858

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem linear_error_bound_of_capacity {Y κ' υ d A ModularBranchData PeriodIsogenyData h_loc_18639 e h_loc_16831 measure_eq_2 IsTerm : ℝ} (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * h_loc_18639 + 2 * (50 * e) * (ModularBranchData + PeriodIsogenyData)) (hcap : Y ≤ κ' - υ + 0 + d * A + h_loc_16831 * ModularBranchData)
    (he0 : 0 ≤ e) (h_loc_16544 : ModularBranchData + PeriodIsogenyData ≤ 3 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) (hP : ModularBranchData ≤ 2 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2)
    (hA : A ≤ measure_eq_2) (h_ne_zero_861 : 0 ≤ A) (he : 100 * e * (3 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) ≤ IsTerm)
    (h_loc_4842 : h_loc_16831 * (2 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) ≤ IsTerm) (h_le_6840 : 0 ≤ h_loc_16831) :
    Y ≤ κ' - υ + measure_eq_2 * √(2 * h_loc_18639 + IsTerm) + IsTerm := by
  have h1 : 2 * (50 * e) * (ModularBranchData + PeriodIsogenyData) ≤ 100 * e * (3 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) := by
    have := mul_le_mul_of_nonneg_left h_loc_16544 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * h_loc_18639 + IsTerm) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ measure_eq_2 * √(2 * h_loc_18639 + IsTerm) := by
    calc d * A ≤ √(2 * h_loc_18639 + IsTerm) * measure_eq_2 := mul_le_mul hds hA h_ne_zero_861 (Real.sqrt_nonneg _)
      _ = measure_eq_2 * √(2 * h_loc_18639 + IsTerm) := mul_comm _ _
  have h3 : h_loc_16831 * ModularBranchData ≤ IsTerm := le_trans (mul_le_mul_of_nonneg_left hP h_le_6840) h_loc_4842
  linarith

theorem flat_bound_of_surjective_tests (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      K.galois_profile_condition Alg_100 a → (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.SmallRangeSequence fun α => Alg_100 (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o))) → place_index p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * Alg_100 (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ h_loc_18639 υ : ℝ, 0 ≤ h_loc_18639 →
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) u ≤ matrix_family_bilinear_form u (w.map_105 p (Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W))) + h_loc_18639 →
      υ ≤ matrix_family_bilinear_form u (weighted_residue_coordinate w p X pos t) →
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (weighted_residue_coordinate w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          measure_eq_2 * √(2 * h_loc_18639 + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := PoleBoundData.ultrascale_ball_residue_estimate hH
  obtain ⟨c₂, h₂⟩ := PoleBoundData.exists_galois_ball_exponent hH
  obtain ⟨c₃, h₃⟩ := PoleBoundData.exists_ball_data_threshold (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_2816 hν X hX hΦ pos hinj hpos ω _ W h_le_2645 h_loc_19624
    h_arg_10944 u hu t ht h_loc_18639 υ h_loc_21922 h_loc_99 h_mem_539
  have hG : PoleBoundData.UltrascaleValuationFamily K Alg_100 a Λ X pos ω W := ⟨h_le_5231, h_loc_2816, hν, hX, hΦ, hinj, h_le_2645, h_loc_19624, h_arg_10944⟩
  obtain ⟨k, is_degree_bound, analytic_continuity_principle_1, hk, h_loc_1877, hBX, h_mem_1894, h_arg_913, h_arg_9179⟩ := PoleBoundData.ultrascale_ball_finite_family_bound hG
  obtain ⟨definable_irreducible_chart_criterion, h_loc_12829, hdy, h_loc_646, h_loc_20036, h_loc_14410⟩ :=
    h₁ c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179
  obtain ⟨huF, h_arg_6118, hdu, huX, h_mem_1737, h_loc_23147⟩ :=
    h₂ c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG k is_degree_bound analytic_continuity_principle_1 hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 hpos u hu
  obtain ⟨hFn, han, he, h_loc_11946⟩ :=
    h₃ c (by omega) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X pos ω W hG analytic_continuity_principle_1 h_mem_1894 t ht
  obtain ⟨constantH_1, scale_by_seven_fifths, C, mem_of_coeff_mem, hC, hκ, h_arg_8794, h_arg_2385, h_loc_19758, hFa⟩ := PoleBoundData.ultrascale_ball_family_estimate_2 hG hk h_loc_1877 hBX h_mem_1894 h_arg_913 h_arg_9179 t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have height_bound_scaled_monomial : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact NormalizedMeasureAction.action_map_add _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact NormalizedMeasureAction.eventually_bounded_scaled_displacement _ k
  have h_loc_25058 := PoleBoundData.filtration_pair_compatible (w.A.res p.1.P) analytic_continuity_principle_1
  have h_loc_18257 := PoleBoundData.filtration_pair_compatible (w.A.res p.1.P) is_degree_bound
  have h_le_6571 : Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top (w.A.res p.1.P)) (analytic_continuity_principle_1.exi_106 (w.A.res p.1.P)) 0 := by
    rw [h_loc_25058.filtration_split_iff]; simp
  have h_loc_5187 : Mri_100.compatible_ring_filtrations (0 : (w.A.res p.1.P).M.F) 0 := by unfold Mri_100.compatible_ring_filtrations; simp
  have h_loc_14012 : matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) u ≤ matrix_family_bilinear_form u (k • w.map_105 p (Λ.field_range_le_of_ratios_generate X)) + h_loc_18639 := by rw [h_loc_646]; exact h_loc_99
  have hdist := subspace_bound_condition.filtration_weighted_condition (fun z => k • z) hg height_bound_scaled_monomial h0 h_loc_25058 definable_irreducible_chart_criterion huF constantH_1 h_loc_12829 h_arg_6118 hdy hdu h_loc_14012
  have h_loc_10245 := PoleBoundData.filtration_matrix_condition_add _ is_degree_bound (PoleBoundData.filtration_matrix_condition_add _ is_degree_bound h_loc_20036 huX) h_arg_2385
  have hC' : scale_by_seven_fifths ⊞₂ C = 0 ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P) := by rw [zero_box_add_1]; exact hC
  have hcap := subspace_bound_condition.isometry_filtration_estimate (fun z => k • z) hg height_bound_scaled_monomial h0 (H := 0) (υ := υ) h_loc_25058 definable_irreducible_chart_criterion huF constantH_1 h_loc_18257 h_loc_10245 h_arg_8794
    h_loc_19758 hC' h_le_6571 h_loc_5187 hFa (h_loc_14410 C mem_of_coeff_mem) (h_mem_1737 C mem_of_coeff_mem) (by simp) (by simp) h_loc_12829.le h_arg_6118.le hκ (by simp) h_mem_539
  have h_loc_13560 : (0 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have h_loc_18248 : isi_100 (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) ≤ measure_eq_2 ^ 3 := by
    rw [(w.residue_map_preserves_invariants p (Λ.field_range_le_of_ratios_generate X)).2]
    have h_loc_23187 : 0 ≤ isi_100 (Λ.field_range_le_of_ratios_generate X) := by simp [isi_100]
    exact (pow_le_pow_iff_left₀ h_loc_23187 (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, dist_add_right_1] at h
    have e1 : isi_100 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : isi_100 x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.map_105 p (Λ.field_range_le_of_ratios_generate X) ⊞₂ u) (analytic_continuity_principle_1.top (w.A.res p.1.P))
  have hP2 := nb (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have h_le_6840 : 0 ≤ (Fintype.card κ : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) := by unfold exists_uniform_approximation_exponent; positivity
  have h_le_6481 : 0 ≤ isi_100 u := by simp [isi_100]
  exact linear_error_bound_of_capacity dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [isi_100]) he h_loc_11946 h_le_6840

end com_125.Field.Quantitative_1.subspace_bound_condition
