module
public import P.EventuallyDistFiltrationLe_M60676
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

namespace ExtendedRiemannHypothesis_1.IndependentSumNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem bounded_parameter_filtration {w : com_125.FlatUltrafilterModel} {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) (A : ℕ) :
    bou_100 Z (weighted_atlas_transform.filtration_eq_self_of_bounded A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  calc w.A.toNormalizedMeasureAction.aeval_preserves_congruence g (weighted_atlas_transform.filtration_eq_self_of_bounded A y) = weighted_atlas_transform.filtration_eq_self_of_bounded A (w.A.toNormalizedMeasureAction.aeval_preserves_congruence g y) :=
        PolynomialMeasure.finite_rank_measure_comparison_1 _ _ A _
    _ = weighted_atlas_transform.filtration_eq_self_of_bounded A y := by rw [e]

theorem bounded_parameter_valuation {w : com_125.FlatUltrafilterModel} {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) : bou_100 Z y.exists_maximal_ideal_of_valuation := by
  intro g hg
  have e : g • y = y := h g hg
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  show w.A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)
  rw [NormalizedMeasureAction.permutation_scalar_action, e]

theorem transform_data_row {w : com_125.FlatUltrafilterModel} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (y u) R) :
    (FiniteIndexData.tra_117 hν y R hy).g = fun u => gal_200 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FiniteIndexData.tra_117, unimodular_family_construction, FiniteIndexData.projective_point_matrix, gal_200, cast_int_matrix]

theorem bounded_lattice_family_estimate {w : com_125.FlatUltrafilterModel} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : characteristic_locus → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (y u) R) (int_109 : ∀ u, bou_100 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : bou_100 Z ((FiniteIndexData.tra_117 hν y R hy).exi_107.exi_113 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => int_109 u g hg
  have hgy : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (g • y u) R := fun u => by rw [int_109 u g hg]; exact hy u
  have h := ExtendedRiemannHypothesis_1.MatrixMeasure_8.unimodular_matrix_family_estimate (fun u => FiniteIndexData.projective_point_matrix (ν u)) (fun u => FiniteIndexData.projective_point_det_ne_zero (ν u))
    (FiniteIndexData.pairwise_projective_cross_products_ne_1 hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (y' u) R), y' = y →
      (unimodular_family_construction (fun u => FiniteIndexData.projective_point_matrix (ν u)) (fun u => FiniteIndexData.projective_point_det_ne_zero (ν u)) (FiniteIndexData.pairwise_projective_cross_products_ne_1 hν) y' R h').exi_107.exi_113 p =
        (unimodular_family_construction (fun u => FiniteIndexData.projective_point_matrix (ν u)) (fun u => FiniteIndexData.projective_point_det_ne_zero (ν u)) (FiniteIndexData.pairwise_projective_cross_products_ne_1 hν) y R hy).exi_107.exi_113 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem uniform_trace_bound_of_injective_labels {w : com_125.FlatUltrafilterModel} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h_mem_481 : siegel_uniformization_1 (exi_114 B Z))
    (D D₁ : weighted_atlas_transform.Data_1 w.A.M K) (h_loc_2606 : ∀ u, D.g u = gal_200 (ν u)) (h_arg_3090 : ∀ u, D₁.g u = gal_200 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, bou_100 Z (P u)) (hQ : ∀ u, bou_100 B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (h_loc_5869 : bou_100 Z c) (hc0 : c.mul_volume_ball_le_lintegral_of_circle_average = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (c ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ ε) :
    matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) x ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) c +
      isi_100 x * (K * (δ₁ + 4) + 10 * K) + isi_100 c * (K * (δ₀ + 2)) +
      (isi_100 (D₁.exi_107.exi_113 ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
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
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist D₁ (FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847)
      (by rw [transform_data_row]; funext u; exact h_arg_3090 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((FiniteIndexData.tra_117 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_loc_19847).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := MetricCone.dist_translate_scaled_sum (P u) (Q u) (a u) (b u)
      rw [MetricCone.binary_sum_comm (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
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
  have h_loc_21736 : matrix_family_bilinear_form F₁ x ≤ matrix_family_bilinear_form z₂ x + isi_100 x * (K * (δ₁ + 4) + 10 * K) := by
    have e := MetricCone.pairing_sub_profile_bound x F₁ z₂
    rw [MetricCone.matrix_family_pairing_comm x F₁, MetricCone.matrix_family_pairing_comm x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (matrix_norm_nonneg x)
    linarith [le_abs_self (matrix_family_bilinear_form F₁ x - matrix_family_bilinear_form z₂ x)]
  have h7 : matrix_family_bilinear_form F₀ c ≤ matrix_family_bilinear_form F c + isi_100 c * (K * (δ₀ + 2)) := by
    have e := MetricCone.pairing_sub_profile_bound c F₀ F
    rw [MetricCone.matrix_family_pairing_comm c F₀, MetricCone.matrix_family_pairing_comm c F] at e
    have e' := mul_le_mul_of_nonneg_left h_loc_906 (matrix_norm_nonneg c)
    linarith [le_abs_self (matrix_family_bilinear_form F₀ c - matrix_family_bilinear_form F c)]
  have h_loc_9582 : isi_100 z₂ ≤ isi_100 F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := ProjectiveKobayashiChain.cone_norm_le_add_dist z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_loc_102 := mul_le_mul_of_nonneg_right h_loc_9582 hε0
  linarith

theorem exceptional_fiber_norm_le {A : DenseRationalPlaceSystem} {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    isi_100 (D.exi_107.exi_113 p) ≤ ∑ v, isi_100 (D.z v) := by
  let D' : weighted_atlas_transform.Data_1 A.M k :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeLocalAnalysis.AverageEstimates.bounded_integral_filtration_zero }
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = 0 := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, D']
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := PrimeLocalAnalysis.paired_integrals_unit A
  have h_mem_2130 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation ≤ 0 := by
    have h := PrimeMatrixConstructions.size_le_of_bounded_filtration (D'.integral_filtration_at_infty hp)
    rwa [h_loc_4634, Nat.cast_zero] at h
  have h_loc_21451 : (D'.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [D'.projection_weight_eq_sum_1 hp]
    simp [D', Mri_100.projection_eq_zero_of_galois]
  have hsq := Mri_100.centered_norm_sq hm (D'.exi_107.exi_113 p)
  have h0 : isi_100 (D'.exi_107.exi_113 p) = 0 := by
    have hc0 : isi_100 (D'.exi_107.exi_113 p).exists_maximal_ideal_of_valuation = 0 := le_antisymm h_mem_2130 (matrix_norm_nonneg _)
    rw [hc0, h_loc_21451] at hsq
    have h2 : isi_100 (D'.exi_107.exi_113 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := weighted_atlas_transform.dist_eval_le_sum_dist D D' rfl p hp
  calc isi_100 (D.exi_107.exi_113 p) ≤ dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) + isi_100 (D'.exi_107.exi_113 p) := PrimeLocalAnalysis.WeightFiltrationSplitting.size_le_dist_add_size _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, isi_100 (D.z v) := rfl

theorem cone_sum_le_add {w : com_125.FlatUltrafilterModel} (a b : w.A.M.F) : isi_100 (a ⊞₂ b) ≤ isi_100 a + isi_100 b := by
  have h := MetricCone.dist_translate_scaled_sum a b 0 0
  rw [MetricCone.box_zero_eq_top] at h
  exact h

theorem local_test_le_add_dist {w : com_125.FlatUltrafilterModel} (x c y : w.A.M.F) : isi_100 x ≤ isi_100 c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : isi_100 x = dist y (x ⊞₂ y) := by rw [MetricCone.binary_sum_comm x y, MetricCone.dist_add_right_1]
  have h2 : isi_100 c = dist y (c ⊞₂ y) := by rw [MetricCone.binary_sum_comm c y, MetricCone.dist_add_right_1]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem dist_filtration_projection_le {w : com_125.FlatUltrafilterModel} {x p : w.A.M.F} {A : ℕ} (hp : filtration_level_condition p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) x ≤ 2 * e + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h1 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded A x) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : filtration_level_condition p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.prime_weight_bound_of_uniform_estimate (A : ℝ≥0) = p := filtration_level_condition.truncate_normalized_eq hp'
  have h2 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p = dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (p.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (Mri_100.lipschitz_scaled_projection (A : ℝ≥0)).dist_le_mul x p
  have h3 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded A x) (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) p
  have h4 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded A x) p x
  rw [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded A x) (x.prime_weight_bound_of_uniform_estimate _)] at h3
  rw [dist_comm p x] at h4
  linarith

end ExtendedRiemannHypothesis_1.IndependentSumNormalForm
