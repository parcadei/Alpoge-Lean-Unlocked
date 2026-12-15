module

public import P.QuadraticScaleErrorBound_M30458
import P.EventuallyDistFiltrationLe_M60676
import P.GaloisRowUpdate_M42384
import P.ConstantSquareCornerBounds_M88703
import P.UnimodularMatrixFamilyEstimate_M75497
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
import P.DistFiltrationLeAdd_M64645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.MatrixMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

namespace MatrixVolume_1

open ExtendedRiemannHypothesis_1.IndependentSumNormalForm

theorem nonzero_minor_coordinate_bound {w : com_125.FlatUltrafilterModel} {K : ℕ} (exists_factorial_unit_threshold_of_std : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Γ : Type}
    {Z : characteristic_locus → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (y u) R) (int_109 : ∀ u, bou_100 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : bou_100 Z ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).exi_107.exi_113 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => int_109 u g hg
  have hgy : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (g • y u) R := fun u => by rw [int_109 u g hg]; exact hy u
  have h := ExtendedRiemannHypothesis_1.MatrixMeasure_8.unimodular_matrix_family_estimate exists_factorial_unit_threshold_of_std dif_105 hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (y' u) R), y' = y →
      (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y' R h').exi_107.exi_113 p = (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).exi_107.exi_113 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem nondegenerate_pair_shift {w : com_125.FlatUltrafilterModel} {K : ℕ} (exists_factorial_unit_threshold_of_std : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * s + exists_factorial_unit_threshold_of_std v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : characteristic_locus → Γ}
    {Z : characteristic_locus → Δ} (h_mem_481 : siegel_uniformization_1 (exi_114 B Z))
    (D D₁ : weighted_atlas_transform.Data_1 w.A.M K) (h_loc_2606 : ∀ u, D.g u = cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std u)) (h_arg_3090 : ∀ u, D₁.g u = cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, bou_100 Z (P u)) (hQ : ∀ u, bou_100 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_loc_5869 : bou_100 Z c) (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ ε) :
    matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) x ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) c +
      isi_100 x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + isi_100 c * ((K : ℝ) * (δ₀ + 2)) +
      (isi_100 (D₁.exi_107.exi_113 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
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
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have log_height_add_le_of_finrank_le : dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).exi_107.exi_113 ((s : ℚ), 1))
      ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap b R₁ hib).exi_107.exi_113 ((s : ℚ), 1) ⊞₂ (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap a R₀ hia).exi_107.exi_113 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using FiniteIndexData.nonzero_minor_point_condition exists_factorial_unit_threshold_of_std dif_105 hap (pt := (s, 1)) ⟨by simp, hoff⟩ h_mem_481 hib hia h_loc_19847 hfb period_pairing_add_left_1
  set F₁ := D₁.exi_107.exi_113 ((s : ℚ), 1) with hF₁
  set F := D.exi_107.exi_113 ((s : ℚ), 1) with hF
  set F₂ := (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).exi_107.exi_113 ((s : ℚ), 1) with hF₂
  set F' := (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap b R₁ hib).exi_107.exi_113 ((s : ℚ), 1) with hF'
  set F₀ := (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap a R₀ hia).exi_107.exi_113 ((s : ℚ), 1) with hF₀
  set y := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist D₁ (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847)
      (by funext u; exact h_arg_3090 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).z u) ≤ δ₁ u + 4 := by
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
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap a R₀ hia) D
      (by funext u; exact (h_loc_2606 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have h_loc_9682 : bou_100 B F' := nonzero_minor_coordinate_bound exists_factorial_unit_threshold_of_std dif_105 hap b R₁ hib hfb hp0
  have h_loc_19806 : bou_100 Z F₀ := nonzero_minor_coordinate_bound exists_factorial_unit_threshold_of_std dif_105 hap a R₀ hia period_pairing_add_left_1 hp0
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

end MatrixVolume_1

open MatrixVolume_1

theorem injective_frequency_trace_bound {w : com_125.FlatUltrafilterModel} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h_mem_481 : siegel_uniformization_1 (exi_114 B Z))
    (D D₁ : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (h_loc_2606 : ∀ u : Fin k, D.g u.castSucc = gal_200 (ν u))
    (h_arg_3090 : ∀ u : Fin k, D₁.g u.castSucc = gal_200 (ν u)) (h_loc_19869 : D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (h_arg_2868 : D₁.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, bou_100 Z (P u)) (hQ : ∀ u, bou_100 B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_loc_5869 : bou_100 Z c) (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ ε) :
    matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) x ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) c +
      isi_100 x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + isi_100 c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (isi_100 (D₁.exi_107.exi_113 ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set exists_factorial_unit_threshold_of_std : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => FiniteIndexData.projective_point_matrix (ν u)) with h_ne_zero_105
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_ne_zero_105, Matrix.det_fin_two_of]
    | cast u => simpa [h_ne_zero_105] using FiniteIndexData.projective_point_det_ne_zero (ν u)
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [h_ne_zero_105, FiniteIndexData.projective_point_matrix]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [h_ne_zero_105, FiniteIndexData.projective_point_matrix]
      | cast u' =>
        have h := FiniteIndexData.pairwise_projective_cross_products_ne_1 hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [h_ne_zero_105] using h
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * s + exists_factorial_unit_threshold_of_std v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_ne_zero_105]
    | cast u =>
      have := hs u
      simp [h_ne_zero_105, FiniteIndexData.projective_point_matrix]
      omega
  have hg : ∀ (E : weighted_atlas_transform.Data_1 w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = gal_200 (ν u)) →
      E.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty → ∀ u, E.g u = cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std u) := by
    intro E hE h_loc_1938 u
    induction u using Fin.lastCases with
    | last =>
      rw [h_loc_1938]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_ne_zero_105, weighted_atlas_transform.projective_point_matrix, cast_int_matrix]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_ne_zero_105, FiniteIndexData.projective_point_matrix, gal_200, cast_int_matrix]
  exact nondegenerate_pair_shift exists_factorial_unit_threshold_of_std dif_105 hap hoff h_mem_481 D D₁ (hg D h_loc_2606 h_loc_19869) (hg D₁ h_arg_3090 h_arg_2868) P Q hP hQ h0 h1 x c h_loc_5869 hc0 hε

end ExtendedRiemannHypothesis_1.BlockNormalForm.MatrixMeasure_4
