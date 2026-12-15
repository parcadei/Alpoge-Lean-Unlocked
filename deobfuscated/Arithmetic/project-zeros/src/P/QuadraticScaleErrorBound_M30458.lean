module
public import P.EventuallyDistFiltrationLe_M60676
public import P.ConeSumLeAdd_M32859
public import P.GaloisRowUpdate_M42384
public import P.ConstantSquareCornerBounds_M88703
public import P.UnimodularMatrixFamilyEstimate_M75497
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsLimitPolynomialSystem_M65294
import P.DistNormalizeLeOfZero_M88122
import P.ResidueWeightEqSucc_M71103
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.MatrixFamilyPairingComm_M10674
import P.ExistsMaximalIdealOfValuation_M89781
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.LieRepresentationOfAdjointGeneration_M73837
import P.ProjectionActionEqZeroOfLoc_M30268
import P.ExceptionalFiberHeightLeSum_M16567
import P.AevalPreservesCongruence_M34102
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.FiltrationLevelConditionBoundedFiltrat_M52114

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasureBounds_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.IndependentSumNormalForm

theorem uniform_joint_comparison {w : com_125.FlatUltrafilterModel} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h_mem_481 : siegel_uniformization_1 (exi_114 B Z))
    (D D₁ : weighted_atlas_transform.Data_1 w.A.M K) (h_loc_2606 : ∀ u, D.g u = gal_200 (ν u)) (h_arg_3090 : ∀ u, D₁.g u = gal_200 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, bou_100 Z (P u)) (hQ : ∀ u, bou_100 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_loc_5869 : bou_100 Z c) (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ ε) :
    matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) x ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) c +
      isi_100 x * ((∑ u, δ₁ u + 14 * K)) + isi_100 c * (K * (δ₀ + 2)) +
      (isi_100 (D₁.exi_107.exi_113 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * K))) * ε := by
  classical
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : siegel_uniformization_1 B := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := siegel_uniformization_1.alg_100 h_mem_481
  choose tendsto_inv_pow_at_top_zero hr0 using fun u => LocalIntegration_1.eventually_dist_filtration_le w (P u)
  choose r1 hr1 using fun u => LocalIntegration_1.eventually_dist_filtration_le w (Q u)
  set R₀ : ℕ := Finset.univ.sup tendsto_inv_pow_at_top_zero with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (weighted_atlas_transform.filtration_eq_self_of_bounded R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R₀ (P u) with h_loc_17518
  set b : Fin K → w.A.M.F := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R₁ (Q u) with h_arg_12842
  have hia : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (a u) R₀ := fun u => weighted_atlas_transform.bounded_integral_filtration_of_element R₀ _
  have hib : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (b u) R₁ := fun u => weighted_atlas_transform.bounded_integral_filtration_of_element R₁ _
  have h_loc_19847 : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (b u ⊞₂ a u) (R₁ + R₀) := fun u => weighted_atlas_transform.is_bounded_integral_filtration.box (hib u) (hia u)
  have period_pairing_add_left_1 : ∀ u, bou_100 Z (a u) := fun u => bounded_parameter_filtration (hP u) R₀
  have hfb : ∀ u, bou_100 B (b u) := fun u => bounded_parameter_filtration (hQ u) R₁
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have log_height_add_le_of_finrank_le : dist ((FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).exi_107.exi_113 ((s : ℚ), 1))
      ((FiniteIndexData.tra_117 hν b R₁ hib).exi_107.exi_113 ((s : ℚ), 1) ⊞₂ (FiniteIndexData.tra_117 hν a R₀ hia).exi_107.exi_113 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using FiniteIndexData.lattice_point_family_comparison hν exists_ad_nilpotent_eigenvector_of_row_pairings h_mem_481 hib hia h_loc_19847 hfb period_pairing_add_left_1
  set F₁ := D₁.exi_107.exi_113 ((s : ℚ), 1) with hF₁
  set F := D.exi_107.exi_113 ((s : ℚ), 1) with hF
  set F₂ := (FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).exi_107.exi_113 ((s : ℚ), 1) with hF₂
  set F' := (FiniteIndexData.tra_117 hν b R₁ hib).exi_107.exi_113 ((s : ℚ), 1) with hF'
  set F₀ := (FiniteIndexData.tra_117 hν a R₀ hia).exi_107.exi_113 ((s : ℚ), 1) with hF₀
  set y := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist D₁ (FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847)
      (by rw [transform_data_row]; funext u; exact h_arg_3090 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := MetricCone.dist_translate_scaled_sum (P u) (Q u) (a u) (b u)
      rw [MetricCone.binary_sum_comm (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_loc_906 : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist (FiniteIndexData.tra_117 hν a R₀ hia) D
      (by rw [transform_data_row]; funext u; exact (h_loc_2606 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((FiniteIndexData.tra_117 hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have spe_100 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have h_loc_9682 : bou_100 B F' := bounded_lattice_family_estimate hν b R₁ hib hfb hp0
  have h_loc_19806 : bou_100 Z F₀ := bounded_lattice_family_estimate hν a R₀ hia period_pairing_add_left_1 hp0
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := by simpa using ExtendedRiemannHypothesis_1.Inv_100.projection_coloring_eq_zero (w := w) 1 B hB
  have hfy : bou_100 B y := by simpa using ExtendedRiemannHypothesis_1.Inv_100.bounded_parameter_set_smul_matrix (w := w) 1 B hB
  have hN := polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) hind (x := F'.exists_maximal_ideal_of_valuation) (x' := y) (y := F₀.exists_maximal_ideal_of_valuation) (y' := c)
    (mem_polar_cone_of_action_eq_zero (Mri_100.filtration_invariant_eq_zero hm F')) (mem_polar_cone_of_action_eq_zero hy0)
    (mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, Mri_100.filtration_invariant_eq_zero hm, hy0]; ring)) (bounded_parameter_valuation h_loc_9682) hfy (bounded_parameter_valuation h_loc_19806) h_loc_5869
  have h_mem_2130 : (F' ⊞₂ F₀).exists_maximal_ideal_of_valuation = F'.exists_maximal_ideal_of_valuation ⊞₂ F₀.exists_maximal_ideal_of_valuation := by
    show (F' ⊞₂ F₀).represents_ultralimit_scalar_action (-(F' ⊞₂ F₀).mul_volume_ball_le_lintegral_of_circle_average) = F'.represents_ultralimit_scalar_action (-F'.mul_volume_ball_le_lintegral_of_circle_average) ⊞₂ F₀.represents_ultralimit_scalar_action (-F₀.mul_volume_ball_le_lintegral_of_circle_average)
    rw [Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm F' (F₀.represents_ultralimit_scalar_action _), Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm F₀ F',
      Mri_100.shift_shift_1, Mri_100.filtration_sum_projection]
    congr 1
    ring
  have h_loc_23388 : (y ⊞₂ c).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hy0, hc0]; ring
  have h4 : matrix_family_bilinear_form z₂ (c ⊞₂ y) = matrix_family_bilinear_form F₀ c + matrix_family_bilinear_form F' y := by
    have e1 : matrix_family_bilinear_form z₂ (c ⊞₂ y) = matrix_family_bilinear_form z₂.exists_maximal_ideal_of_valuation (y ⊞₂ c) := by
      rw [MetricCone.binary_sum_comm c y]
      show matrix_family_bilinear_form z₂ (y ⊞₂ c) = matrix_family_bilinear_form (z₂.represents_ultralimit_scalar_action (-z₂.mul_volume_ball_le_lintegral_of_circle_average)) (y ⊞₂ c)
      rw [Mri_100.pairing_translate_left, h_loc_23388]; ring
    have e2 : matrix_family_bilinear_form F'.exists_maximal_ideal_of_valuation y = matrix_family_bilinear_form F' y := by
      show matrix_family_bilinear_form (F'.represents_ultralimit_scalar_action (-F'.mul_volume_ball_le_lintegral_of_circle_average)) y = matrix_family_bilinear_form F' y
      rw [Mri_100.pairing_translate_left, hy0]; ring
    have spe_100 : matrix_family_bilinear_form F₀.exists_maximal_ideal_of_valuation c = matrix_family_bilinear_form F₀ c := by
      show matrix_family_bilinear_form (F₀.represents_ultralimit_scalar_action (-F₀.mul_volume_ball_le_lintegral_of_circle_average)) c = matrix_family_bilinear_form F₀ c
      rw [Mri_100.pairing_translate_left, hc0]; ring
    rw [e1, hz₂, h_mem_2130, hN.2.1, e2, spe_100]; ring
  have h5 : matrix_family_bilinear_form F' y + matrix_family_bilinear_form F₀ y ≤ matrix_family_bilinear_form z₂ y := by
    have e := MetricCone.pairing_box_add_of_opposite y F' F₀
    rw [MetricCone.matrix_family_pairing_comm y F', MetricCone.matrix_family_pairing_comm y F₀, MetricCone.matrix_family_pairing_comm y] at e
    exact e
  have abv_100 : matrix_family_bilinear_form F₀ y = 0 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) hind.symm h_loc_19806).2
  have h2 := MetricCone.pairing_box_add_of_opposite z₂ x y
  have h3 : matrix_family_bilinear_form z₂ (x ⊞₂ y) ≤ matrix_family_bilinear_form z₂ (c ⊞₂ y) + isi_100 z₂ * ε := by
    have e := MetricCone.pairing_sub_profile_bound z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (matrix_norm_nonneg z₂)
    linarith [le_abs_self (matrix_family_bilinear_form z₂ (x ⊞₂ y) - matrix_family_bilinear_form z₂ (c ⊞₂ y))]
  have h_loc_21736 : matrix_family_bilinear_form F₁ x ≤ matrix_family_bilinear_form z₂ x + isi_100 x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := MetricCone.pairing_sub_profile_bound x F₁ z₂
    rw [MetricCone.matrix_family_pairing_comm x F₁, MetricCone.matrix_family_pairing_comm x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (matrix_norm_nonneg x)
    linarith [le_abs_self (matrix_family_bilinear_form F₁ x - matrix_family_bilinear_form z₂ x)]
  have h7 : matrix_family_bilinear_form F₀ c ≤ matrix_family_bilinear_form F c + isi_100 c * (K * (δ₀ + 2)) := by
    have e := MetricCone.pairing_sub_profile_bound c F₀ F
    rw [MetricCone.matrix_family_pairing_comm c F₀, MetricCone.matrix_family_pairing_comm c F] at e
    have e' := mul_le_mul_of_nonneg_left h_loc_906 (matrix_norm_nonneg c)
    linarith [le_abs_self (matrix_family_bilinear_form F₀ c - matrix_family_bilinear_form F c)]
  have h_loc_9582 : isi_100 z₂ ≤ isi_100 F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := ProjectiveKobayashiChain.cone_norm_le_add_dist z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_loc_102 := mul_le_mul_of_nonneg_right h_loc_9582 hε0
  linarith


theorem quadratic_scale_error_bound_1 {k K a ε σ' T e₀ M Θ c mem_succ_of_bounded_iteration h_loc_20774 S sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_loc_10277 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_le_7902 : 0 ≤ M * Θ ^ 2) (h_arg_13495 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (matrix_submodule_geometry : D ≤ 5) (h_le_8679 : 0 ≤ mem_succ_of_bounded_iteration) (hnx : mem_succ_of_bounded_iteration ≤ a + ε) (hS : S ≤ K + D * k * σ' * ε)
    (h_loc_12245 : h_loc_20774 ≤ S + 3 * k * σ' * T) :
    mem_succ_of_bounded_iteration * (S + 14 * K) + a * (K * (e₀ + 2)) + (h_loc_20774 + (S + 14 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_6533 : 0 ≤ σ' := by linarith
  have adj_101 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have h_loc_4945 : mem_succ_of_bounded_iteration * (S + 14 * K) ≤ mem_succ_of_bounded_iteration * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_le_8679
  have h_loc_17732 : mem_succ_of_bounded_iteration * (15 * K + D * (k * σ' * ε)) ≤ (a + ε) * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_right hnx (by positivity)
  have f1 : D * (k * σ' * ε) * a ≤ 5 * (k * σ' * ε) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right matrix_submodule_geometry hP) h_loc_10277 ha0 (by positivity)
  have f2 : D * (k * σ' * ε) * ε ≤ 5 * (k * σ' * ε) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right matrix_submodule_geometry hP) congruent_one_pow hε0 (by positivity)
  have map_ring_bifiltration_exp_mul_exp : K * ε ≤ 2 * k * σ' * ε := by
    have h1 : K * ε ≤ 2 * k * ε := mul_le_mul_of_nonneg_right hK2 hε0
    have h2 : 2 * k * ε * 1 ≤ 2 * k * ε * σ' := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have lie_bracket_matrix_intertwine : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have bracket_eq_zero_of_fixed : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have bracket_map_of_fixed_vector : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 matrix_comparison_of_local_data
  have trace_matrix_mul_vec_eq_zero : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have measure_bound_at_eight : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have measure_condition_nine : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have joint_observable_some_none : k * σ' * ε * (8 * T + 77) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_loc_14114 : h_loc_20774 * ε ≤ (S + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_loc_12245 hε0
  have h_loc_22368 : S * ε ≤ (K + D * k * σ' * ε) * ε := mul_le_mul_of_nonneg_right hS hε0
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg matrix_comparison_of_local_data h_le_7902
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  have h_le_4943 : 0 ≤ k * σ' * ε * T ^ 2 := by positivity
  linarith [h_loc_4945, h_loc_17732, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, measure_condition_nine, joint_observable_some_none, h_loc_14114, h_loc_22368]

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasureBounds_3
