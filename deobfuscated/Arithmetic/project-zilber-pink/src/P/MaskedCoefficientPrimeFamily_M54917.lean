module
public import P.ProjectionZeroImp_M71341
public import P.FinsetSumMemCone_M52545
public import P.BoundedZeroProjectionBoxCone_M42671

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

theorem masked_coefficient_prime_family (hI : masked_coefficient_condition_1 h) (p : PadicComplexValuation L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ h_arg_11239 h_arg_3606 h_arg_12017 h_loc_18173 gamma_intertwines : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (h_arg_11239 α)]
    [∀ α, Fintype (h_arg_3606 α)] [∀ α, Fintype (h_arg_12017 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, characteristic_locus → Γ₁ α) (Y₀ : ∀ α, characteristic_locus → Γ₂ α) (X : ∀ α, characteristic_locus → h_arg_11239 α) (Y' : ∀ α, characteristic_locus → h_arg_3606 α)
    (Rx : ∀ α, characteristic_locus → h_arg_12017 α) (C : ∀ α, characteristic_locus → h_loc_18173 α) (restricted_exponent_type : ∀ α, characteristic_locus → gamma_intertwines α) (G : characteristic_locus → Θ)
    (hU : siegel_uniformization_1 (exi_114 (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, observable_relation (C α) (exi_114 (X'' α) (Y₀ α))) (h_loc_17455 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, siegel_uniformization_1 (exi_114 (X α) (Y' α))) (h_loc_5549 : ∀ α, observable_relation (exi_114 (X α) (Y' α)) (exi_114 (X'' α) (Y₀ α)))
    (h_loc_5191 : ∀ α, observable_relation (exi_114 (X'' α) (Y₀ α)) (exi_114 (X α) (Y' α))) (h_le_6567 : ∀ α, observable_relation (restricted_exponent_type α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (witt_lift_matrix_condition h.W (exi_114 (X'' α) (C α))) (witt_lift_matrix_condition h.W (exi_114 (restricted_exponent_type α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : mem_polar_cone_1 y) (hy : bou_100 (fun ω α => X α ω) y) {o : ℝ} (h_le_1001 : 0 ≤ o)
    (ho : ∀ α, -o ≤ matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (C α))) {r : h.W.M.F} (hr0 : mem_polar_cone_1 r) (hr : bou_100 G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        isi_100 y * (Fintype.card σ * s₀ * φ) ≤
      (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant h.W (fun α => exi_114 (restricted_exponent_type α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.is_dense_of_hypotheses
  set T : ∀ α, characteristic_locus → (Γ₁ α × Γ₂ α) × h_arg_12017 α := fun α => exi_114 (exi_114 (X'' α) (Y₀ α)) (Rx α) with h_arg_14208
  have hU' : siegel_uniformization_1 (exi_114 (fun ω α => T α ω) G) := hU
  obtain ⟨h_loc_23, -, hle_120⟩ := uniform_pair_iff.1 hU'
  obtain ⟨h_loc_9384, h_mem_1883⟩ := joint_iff_marginals_and_independence.1 h_loc_23
  have h_loc_10636 := indep_coordinate_rest hU'
  have h_loc_10384 : ∀ α, Indep (exi_114 (X'' α) (Y₀ α)) (Rx α) := fun α => (uniform_pair_iff.1 (h_loc_9384 α)).2.2
  have jet_eval : ∀ α, observable_relation (exi_114 (X'' α) (Y₀ α)) (T α) := fun α => FiniteMeasureModels.observable_relation_prime_power_zero_one _ _
  have h_loc_3924 : ∀ α, observable_relation (Rx α) (T α) := fun α => FiniteMeasureModels.coordinate_pair_relation _ _
  have h_loc_16853 : ∀ α, observable_relation (X'' α) (T α) := fun α => observable_relation_trans (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (jet_eval α)
  have definable_polynomial_system : ∀ α, observable_relation (C α) (T α) := fun α => observable_relation_trans (hC α) (jet_eval α)
  have h_loc_22174 : ∀ α, observable_relation (X α) (exi_114 (X'' α) (Y₀ α)) :=
    fun α => observable_relation_trans (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (h_loc_5549 α)
  have h_loc_6131 : ∀ α, observable_relation (Y' α) (exi_114 (X'' α) (Y₀ α)) :=
    fun α => observable_relation_trans (FiniteMeasureModels.coordinate_pair_relation _ _) (h_loc_5549 α)
  have variable_mem_family : ∀ α, observable_relation (X α) (T α) := fun α => observable_relation_trans (h_loc_22174 α) (jet_eval α)
  have h_loc_5802 : ∀ α, observable_relation (Y' α) (T α) := fun α => observable_relation_trans (h_loc_6131 α) (jet_eval α)
  have h_loc_9229 : ∀ α, observable_relation (restricted_exponent_type α) (T α) := fun α => observable_relation_trans (h_le_6567 α) (variable_mem_family α)
  have h_loc_21057 : ∀ α, observable_relation (restricted_exponent_type α) (exi_114 (X'' α) (Y₀ α)) := fun α => observable_relation_trans (h_le_6567 α) (h_loc_22174 α)
  have hL : ∀ α, Loc (T α) := fun α => (h_loc_9384 α).1
  have i₁ : ∀ α, Indep (C α) (exi_114 (X'' α) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_assoc (h_loc_17455 α) ((h_loc_10636 α).mono (observable_relation_pair_1 (definable_polynomial_system α) (h_loc_16853 α)) (FiniteMeasureModels.random_variable_relation_refl _))
  have h_loc_3972 : ∀ α, Indep (X α) (Y' α) := fun α => (uniform_pair_iff.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (exi_114 (X α) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_assoc (h_loc_3972 α).symm ((h_loc_10636 α).mono (observable_relation_pair_1 (h_loc_5802 α) (variable_mem_family α)) (FiniteMeasureModels.random_variable_relation_refl _))
  have i₄ : ∀ α, Indep (Rx α)
      (exi_114 (exi_114 (X'' α) (Y₀ α)) (exi_114 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_assoc (h_loc_10384 α).symm ((h_loc_10636 α).mono (observable_relation_pair_1 (h_loc_3924 α) (jet_eval α)) (FiniteMeasureModels.random_variable_relation_refl _))

  set a : σ → h.W.M.F := fun α => s α • witt_lift_matrix_condition h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • witt_lift_matrix_condition h.W (restricted_exponent_type α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z} :=
    fun α => com_125.Field.Quantitative_1.smul_observable_mem (hL α) (h_loc_16853 α) (s α)
  have wed_100 : ∀ α, v α ∈ {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z} :=
    fun α => com_125.Field.Quantitative_1.smul_observable_mem (hL α) (h_loc_9229 α) (s α)
  have h_subset_92 : ∀ α, PrimeLocalAnalysis.bou_100 (X'' α) (a α) :=
    fun α => (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc ((hL α).smooth_curve_pair_function (h_loc_16853 α)))
  have h_le_8802 : ∀ α, PrimeLocalAnalysis.bou_100 (X α) (v α) :=
    fun α => ((box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc ((hL α).smooth_curve_pair_function (h_loc_9229 α)))).mono (h_le_6567 α)
  have h_loc_18550 : ∀ α, PrimeLocalAnalysis.bou_100 (exi_114 (X'' α) (Y₀ α)) (v α) :=
    fun α => ((box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc ((hL α).smooth_curve_pair_function (h_loc_9229 α)))).mono (h_loc_21057 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ r)) with hψ
  have s₁ := com_125.Field.Quantitative_1.polar_cone_independent_coordinates hI p h_mem_1883 hle_120 hr hr0 hy0 ha h_subset_92 i₁ definable_polynomial_system s
  have h_loc_12865 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • witt_lift_matrix_condition h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • witt_lift_matrix_condition h.W (Y' α)
  have hac : ∀ α, ac α = s α • witt_lift_matrix_condition h.W (exi_114 (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(independent_sum_and_orthogonality (h_loc_17455 α).symm).1, smul_metric_cone_box]
  have he : ∀ α, e α = s α • witt_lift_matrix_condition h.W (exi_114 (restricted_exponent_type α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(independent_sum_and_orthogonality ((h_loc_3972 α).mono (h_le_6567 α) (FiniteMeasureModels.random_variable_relation_refl _))).1, smul_metric_cone_box]
  have hK : ∀ α, BoxCone {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z} := fun α => com_125.Field.Quantitative_1.bounded_zero_projection_box_cone _
  have h_mem_96 : ∀ α, ac α ∈ {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (com_125.Field.Quantitative_1.smul_observable_mem (hL α) (definable_polynomial_system α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z} :=
    fun α => (hK α).box _ (wed_100 α) _ (com_125.Field.Quantitative_1.smul_observable_mem (hL α) (h_loc_5802 α) (s α))
  have h_loc_5886 : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | mem_polar_cone_1 z ∧ PrimeLocalAnalysis.bou_100 (T α) z}) →
      (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ r).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun x hx => by
    rw [Mri_100.filtration_sum_projection, ((com_125.Field.Quantitative_1.bounded_zero_projection_box_cone (h := h) (fun ω α => T α ω)).prime_power_fiber_scaling_finset_sum (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.mul_volume_ball_le_lintegral_of_circle_average, hr0.mul_volume_ball_le_lintegral_of_circle_average, add_zero]
  have hdist : dist (prime_power_fiber_scaling_finset_sum Finset.univ ac ⊞₂ r) (prime_power_fiber_scaling_finset_sum Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, MetricCone.dist_smul_smul]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := abs_pairing_sub_le (h.exists_alg_closed_valuation_extension p) hy0.mul_volume_ball_le_lintegral_of_circle_average hy0.mul_volume_ball_le_lintegral_of_circle_average (h_loc_5886 ac h_mem_96) (h_loc_5886 e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ isi_100 y := dist_nonneg
  have s₂' : ψ ac - isi_100 y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := com_125.Field.Quantitative_1.polar_cone_family_estimate_1 hI p h_mem_1883 hle_120 hr hr0 hy0 wed_100 h_le_8802 (fun α => FiniteMeasureModels.uniformization_right (hXY α)) i₃ h_loc_5802
    (fun α => com_125.Field.Quantitative_1.observable_relation_transfer hy variable_mem_family α (FiniteMeasureModels.random_variable_relation_refl _)) s
  have s₄ := com_125.Field.Quantitative_1.polar_cone_independent_coordinates hI p h_mem_1883 hle_120 hr hr0 hy0 wed_100 h_loc_18550 i₄ h_loc_3924 s
  have h_loc_8342 : ∑ α, (s α : ℝ) * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := com_125.Field.Quantitative_1.observable_relation_transfer (h := h) (G := G) hy variable_mem_family α (h_loc_22174 α)
    have hip := bilinear_pair_of_indep (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have product_index_transfer : (fun α => v α ⊞₂ s α • witt_lift_matrix_condition h.W (Rx α)) =
      fun α => s α • witt_lift_matrix_condition h.W (exi_114 (restricted_exponent_type α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(independent_sum_and_orthogonality ((h_loc_10384 α).mono (h_loc_21057 α) (FiniteMeasureModels.random_variable_relation_refl _))).1, smul_metric_cone_box]
  rw [product_index_transfer, h_loc_8342, add_zero] at s₄
  have h_loc_19833 : exists_iterate_close_to_constant h.W X'' s = prime_power_fiber_scaling_finset_sum Finset.univ a := rfl
  have h_loc_16548 : exists_iterate_close_to_constant h.W (fun α => exi_114 (restricted_exponent_type α) (Rx α)) s =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => s α • witt_lift_matrix_condition h.W (exi_114 (restricted_exponent_type α) (Rx α)) := rfl
  rw [h_loc_19833, h_loc_16548]
  change ψ a - _ - _ ≤ ψ (fun α => s α • witt_lift_matrix_condition h.W (exi_114 (restricted_exponent_type α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * matrix_family_bilinear_form y (witt_lift_matrix_condition h.W (C α)) ≤ ψ ac := s₁
  have h_le_5563 : ψ e ≤ ψ v := s₃
  linarith

end com_125.Field.Quantitative_1
