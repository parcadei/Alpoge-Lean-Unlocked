module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.DisjointFamilyEstimate_M10878
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.ThetaIntervalEstimate_M67300
public import P.ProjectiveResidueFormBound_M04298
public import P.FamilyBoundSmul_M43210
public import P.DenMulMatrixEqOne_M29024
public import P.ExistsExponentialCountingParameters_M52070
public import P.ReduceLieEquationsNeZero_M28180
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrability_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : characteristic_locus → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : characteristic_locus → ZMod (p ^ n)}


theorem integrable_of_measurable_bounded {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ, |f μ| ≤ C) :
    Integrable f (rea_101 p) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using hC μ)

theorem integrable_local_mean_square {f : ℝ → ℝ≥0} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ C) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ)) (rea_101 p) := by
  refine integrable_of_measurable_bounded (p := p) (measurable_coe_nnreal_real.comp (hf.indicator mea_101)) (max C 0)
    fun μ => ?_
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, NNReal.abs_eq]
    exact (hC μ hμ).trans (le_max_left _ _)
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

theorem measurable_recursive_weight {U : Set ℝ} (hU : MeasurableSet U) : Measurable (recursive_weight_bound U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem weight_le_of_valuation_le (hW : pri_102) {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : (recursive_weight_bound U μ : ℝ) ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [recursive_weight_bound, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (by linarith [h.1] : (0 : ℝ) ≤ μ)]
    exact h.2.le
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

theorem integrable_recursive_weight (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    Integrable (fun μ => (recursive_weight_bound U μ : ℝ)) (rea_101 p) :=
  integrable_of_measurable_bounded (p := p) (measurable_coe_nnreal_real.comp (measurable_recursive_weight hU)) p fun μ => by
    rw [NNReal.abs_eq]; exact weight_le_of_valuation_le hW hUI μ

omit [Fact p.Prime] in
theorem recursive_weight_zero_off_support {U : Set ℝ} (hUI : U ⊆ ima_100 p) {μ : ℝ} (hμ : μ ∉ ima_100 p) : recursive_weight_bound U μ = 0 := by
  have : μ ∉ U := fun h => hμ (hUI h)
  simp [recursive_weight_bound, Set.indicator_of_notMem this]

theorem abs_tsub_sub_tsub_le (x y x' y' : ℝ≥0) :
    |((x - y : ℝ≥0) : ℝ) - ((x' - y' : ℝ≥0) : ℝ)| ≤ |(x : ℝ) - x'| + |(y : ℝ) - y'| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  rcases le_total ((x : ℝ) - y) 0 with h1 | h1 <;> rcases le_total ((x' : ℝ) - y') 0 with h2 | h2 <;>
    simp only [max_eq_right h1, max_eq_left h1, max_eq_right h2, max_eq_left h2] <;>
    cases abs_cases ((x : ℝ) - x') <;> cases abs_cases ((y : ℝ) - y') <;> cases abs_cases (((x : ℝ) - y) - (x' - y')) <;>
    first | (rw [abs_of_nonneg (by linarith)]; linarith) | (rw [abs_of_nonpos (by linarith)]; linarith) | linarith



theorem uniformization_trace {L₁ L₂ : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L₁ L₂) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    siegel_uniformization_1 (exi_114 L₁ L₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact PrimeIndexedMeasures.siegel_uniformization_linear_combination hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

omit [W.IsDense] in
theorem family_bound_component {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : nonnegative_function_family_bound n (pri_103 j γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold pri_103; split_ifs
    · exact hm
    · exact measurable_const
  · unfold pri_103; split_ifs
    · exact hB μ
    · simp
  · unfold pri_103; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · simp
    · exact le_rfl
  · unfold pri_103; funext μ; simp [show ¬ m < j by omega]

theorem constant_profile_filtration_sum {L₁ : characteristic_locus → ZMod (p ^ n)} (hW : pri_102) (hL : siegel_uniformization_1 L₁) (t : ℝ≥0) :
    t • witt_lift_matrix_condition W L₁ = sum_filtration_increments S n (pri_103 n fun _ => t) L₁ := by
  have h1 := rare_error_matrix_condition S hW (le_refl n) hL
  have h_loc_10644 : dist_le_of_rare_residue_error p n ∘ L₁ = L₁ := by funext ω; simp [dist_le_of_rare_residue_error]
  rw [h_loc_10644] at h1
  have hs := sum_filtration_increments_smul S (family_bound_component (n := n) (γ := fun _ => (1 : ℝ≥0)) measurable_const
    ⟨1, fun _ => le_rfl⟩ le_rfl) t hL
  have he : t • pri_103 n (fun _ => (1 : ℝ≥0)) = pri_103 n (fun _ => t) := by
    funext i μ
    simp only [pri_103, Pi.smul_apply]
    split_ifs <;> simp
  rw [he] at hs
  rw [hs, ← h1]
  rfl

theorem scaled_diagonal_le_pairing {φ : ℕ → ℝ → ℝ≥0} (hφ : nonnegative_function_family_bound n φ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (hF : projective_direction_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : characteristic_locus → Δ'} (hZ' : Indep L Z') :
    t * paired_integrals_eq_diagonal p n φ ≤ matrix_family_bilinear_form (t • witt_lift_matrix_condition W (exi_114 L Z')) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [← projective_residue_weight_diag S hφ hE v, uniformized_line_comparison S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  have h_le_2234 := uniformization_trace hF hE
  have h1 := pairing_box_add_of_opposite (t • witt_lift_matrix_condition W (exi_114 L Z')) (sum_filtration_increments S n φ L) (sum_filtration_increments S n φ L')
  rw [bilinear_form_smul_left, bilinear_form_smul_left, filtration_pairing_eq_diagonal S hφ h_le_2234.exists_level_three_translate hZ'] at h1
  have hu : admissible_parameter (witt_lift_matrix_condition W (exi_114 L Z')) := (bounded_parameter_set_of_loc (Loc.exi_114 hZ'.1 hZ'.2.1)).parameter_condition_of_local (Loc.exi_114 hZ'.1 hZ'.2.1)
  have h2 := pairing_increments_nonneg S hφ h_le_2234.snd hu
  rw [matrix_family_pairing_comm] at h2
  have ht : (0 : ℝ) ≤ t := t.2
  nlinarith

theorem prime_pairing_const_recursive {U : Set ℝ} (hUI : U ⊆ ima_100 p) (t : ℝ≥0) :
    pri_101 p (com_125.mat_100 p fun _ => t) (recursive_weight_bound U) = t * prime_profile_value p (recursive_weight_bound U) := by
  unfold pri_101 prime_profile_value
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

theorem scaled_projective_pairing_nonneg {Δ' : Type} {Z' : characteristic_locus → Δ'} (hZ' : Loc Z') (t : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ matrix_family_bilinear_form (t • witt_lift_matrix_condition W Z') (projective_residue_weight S n b e E₁ E₂ w) := by
  have hl := (uniformization_projective_transform (p := p) hE w).1
  have hu : admissible_parameter (witt_lift_matrix_condition W Z') := (bounded_parameter_set_of_loc hZ').parameter_condition_of_local hZ'
  have h1 := pairing_box_add_of_opposite (t • witt_lift_matrix_condition W Z') (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) (sum_filtration_increments S n e (projective_cases E₁ E₂ w))
  have h2 := pairing_increments_nonneg S hb hl.exists_level_three_translate hu
  have h3 := pairing_increments_nonneg S he hl.snd hu
  rw [matrix_family_pairing_comm] at h2 h3
  rw [bilinear_form_smul_left, bilinear_form_smul_left] at h1
  have ht : (0 : ℝ) ≤ t := t.2
  have : 0 ≤ (t : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W Z') (sum_filtration_increments S n b (projective_linear_combination E₁ E₂ w)) +
      t * matrix_family_bilinear_form (witt_lift_matrix_condition W Z') (sum_filtration_increments S n e (projective_cases E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem projective_window_estimate (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (h_arg_13891 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (wed_100 : v ∉ N) (hF : projective_direction_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : characteristic_locus → Δ'}
    (hZ' : Indep L Z') :
    m * (t * prime_profile_value p (recursive_weight_bound U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • witt_lift_matrix_condition W (exi_114 L Z')) (theta_scalar_extension S n N U m E₁ E₂) := by
  have h_le_2234 := uniformization_trace hF hE
  rw [(independent_sum_and_orthogonality hZ').1, smul_metric_cone_box, constant_profile_filtration_sum S hW h_le_2234.exists_level_three_translate t]
  have hb := TranscendentalParameter.estimate_add_limit_le_translate (theta_scalar_extension S n N U m E₁ E₂) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
    (sum_filtration_increments S n (pri_103 n fun _ => t) L) (t • witt_lift_matrix_condition W Z')
  have hgb : ∃ B : ℝ≥0, ∀ μ, recursive_weight_bound U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_arg_13891 hμ).2
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]⟩
  have hg := projective_residue_form_bound S hW hU hUI hm hk hE (t • witt_lift_matrix_condition W Z')
  have hpos : 0 ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, matrix_family_bilinear_form (t • witt_lift_matrix_condition W Z')
      (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact scaled_projective_pairing_nonneg S hZ'.2.1 t (family_bound_component (measurable_recursive_weight hU) hgb (by omega))
      (family_bound_component (measurable_recursive_weight hU) hgb (by omega)) hE w
  have hpb := theta_interval_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by rw [NNReal.coe_min, Real.coe_toNNReal _ hhi]; exact min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [prime_pairing_const_recursive hUI] at hpb
  linarith


theorem measurable_projective_family_weight_1 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Measurable (projective_family_weight N d m) := by
  unfold projective_family_weight
  refine Measurable.real_toNNReal ((Finset.measurable_sum _ fun w _ => ?_).sub (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((measurable_coe_nnreal_real.comp (hd w)).min measurable_id)).sub
    (measurable_coe_nnreal_real.comp (hd w))

omit [Fact p.Prime] in
theorem projective_family_weight_le_card_mul (hW : pri_102) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ}
    (hμ : μ ∈ ima_100 p) : (projective_family_weight N d m μ : ℝ) ≤ N.card * p := by
  rw [hW.1 p] at hμ
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hμp : μ ≤ p := hμ.2.le
  unfold projective_family_weight
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  have hs : ∑ w ∈ N, (2 * min (d w m μ : ℝ) μ - d w m μ) ≤ ∑ w ∈ N, (p : ℝ) :=
    Finset.sum_le_sum fun w _ => by
      have h1 := min_le_left (d w m μ : ℝ) μ
      have h2 := min_le_right (d w m μ : ℝ) μ
      linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem abs_projective_weight_sub_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(projective_family_weight N (a₁ - c₁) m μ : ℝ) - projective_family_weight N (a₂ - c₂) m μ| ≤ N.card * (2 * δ) := by
  refine (projective_family_weight_difference_le (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans ?_
  have : ∑ v ∈ N, |((a₁ - c₁) v m μ : ℝ) - (a₂ - c₂) v m μ| ≤ ∑ v ∈ N, 2 * δ :=
    Finset.sum_le_sum fun v _ => by
      simp only [Pi.sub_apply]
      have := abs_tsub_sub_tsub_le (a₁ v m μ) (c₁ v m μ) (a₂ v m μ) (c₂ v m μ)
      linarith [(nonvanishing_on_closed_ball_of_frequently v).1, (nonvanishing_on_closed_ball_of_frequently v).2]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem aggregate_profile_difference_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) (μ : ℝ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(aggregate_projective_profiles N a₁ c₁ m μ : ℝ) - aggregate_projective_profiles N a₂ c₂ m μ| ≤ N.card * (2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (nonvanishing_on_closed_ball_of_frequently OnePoint.infty).1
  by_cases hμ : μ ∈ ima_100 p
  · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have hg := abs_projective_weight_sub_le (N := N) m μ nonvanishing_on_closed_ball_of_frequently
    have hS : |((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) - ((∑ v ∈ N, (a₂ v m μ + c₂ v m μ) : ℝ≥0) : ℝ)| ≤
        N.card * (2 * δ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ v ∈ N, |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)| ≤ ∑ v ∈ N, 2 * δ :=
        Finset.sum_le_sum fun v _ => by
          have h1 := (nonvanishing_on_closed_ball_of_frequently v).1
          have h2 := (nonvanishing_on_closed_ball_of_frequently v).2
          calc |((a₁ v m μ : ℝ) + c₁ v m μ) - (a₂ v m μ + c₂ v m μ)|
              = |((a₁ v m μ : ℝ) - a₂ v m μ) + (c₁ v m μ - c₂ v m μ)| := by ring_nf
            _ ≤ |(a₁ v m μ : ℝ) - a₂ v m μ| + |(c₁ v m μ : ℝ) - c₂ v m μ| := abs_add_le _ _
            _ ≤ 2 * δ := by linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have ht := abs_tsub_sub_tsub_le (∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) (projective_family_weight N (a₁ - c₁) m μ)
      (∑ v ∈ N, (a₂ v m μ + c₂ v m μ)) (projective_family_weight N (a₂ - c₂) m μ)
    rw [← sub_div, abs_div, abs_two]
    linarith
  · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, abs_zero]
    positivity

theorem integral_comparison_of_pointwise_le {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {ChainMatrixConditions ConjugatePeriodLattice D : ℝ}
    (hCf : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ ChainMatrixConditions) (h_mem_990 : ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ ConjugatePeriodLattice) (hD : 0 ≤ D)
    (h : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ g μ + D) :
    prime_profile_value p (com_125.mat_100 p f) ≤ prime_profile_value p (com_125.mat_100 p g) + D * (rea_101 p).real Set.univ := by
  unfold prime_profile_value
  have hi := (integrable_local_mean_square hg h_mem_990).add (integrable_const D)
  calc ∫ μ, (com_125.mat_100 p f μ : ℝ) ∂rea_101 p ≤ ∫ μ, ((com_125.mat_100 p g μ : ℝ) + D) ∂rea_101 p := by
        refine integral_mono (integrable_local_mean_square hf hCf) hi fun μ => ?_
        by_cases hμ : μ ∈ ima_100 p
        · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact h μ hμ
        · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hD]
    _ = ∫ μ, (com_125.mat_100 p g μ : ℝ) ∂rea_101 p + D * (rea_101 p).real Set.univ := by
        rw [integral_add (integrable_local_mean_square hg h_mem_990) (integrable_const D), integral_const, smul_eq_mul, mul_comm]

theorem int_112 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {ChainMatrixConditions ConjugatePeriodLattice D : ℝ}
    (hCf : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ ChainMatrixConditions) (h_mem_990 : ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ ConjugatePeriodLattice) (hD : 0 ≤ D)
    (h : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ g μ + D) (t : ℝ≥0) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p fun μ => min t μ.toNNReal) ≤
      pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p fun μ => min t μ.toNNReal) + D * t * (rea_101 p).real Set.univ := by
  unfold pri_101
  have hw : Measurable fun μ : ℝ => min t μ.toNNReal := measurable_const.min measurable_real_toNNReal
  have hwb : ∀ μ, (com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) ≤ t := fun μ => by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have h_lt_729 : Measurable fun μ => (com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) :=
    measurable_coe_nnreal_real.comp (hw.indicator mea_101)
  have height_bound_prod : ∀ {F : ℝ → ℝ≥0} (hF : Measurable F) {C : ℝ} (hC : ∀ μ ∈ ima_100 p, (F μ : ℝ) ≤ C),
      Integrable (fun μ => ((com_125.mat_100 p F μ * com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ)) (rea_101 p) := by
    intro F hF C hC
    refine integrable_of_measurable_bounded (p := p) ?_ (max C 0 * t) fun μ => ?_
    · simp only [NNReal.coe_mul]
      exact (measurable_coe_nnreal_real.comp (hF.indicator mea_101)).mul h_lt_729
    · simp only [NNReal.coe_mul, abs_mul, NNReal.abs_eq]
      refine mul_le_mul ?_ (hwb μ) (by positivity) (by positivity)
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact (hC μ hμ).trans (le_max_left _ _)
      · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have hi := (height_bound_prod hg h_mem_990).add (integrable_const (D * t))
  calc ∫ μ, ((com_125.mat_100 p f μ * com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) ∂rea_101 p
        ≤ ∫ μ, (((com_125.mat_100 p g μ * com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ≥0) : ℝ) + D * t) ∂rea_101 p := by
        refine integral_mono (height_bound_prod hf hCf) hi fun μ => ?_
        simp only [NNReal.coe_mul]
        have hw0 : (0 : ℝ) ≤ com_125.mat_100 p (fun μ : ℝ => min t μ.toNNReal) μ := NNReal.coe_nonneg _
        by_cases hμ : μ ∈ ima_100 p
        · have e1 : (com_125.mat_100 p f μ : ℝ) = f μ := by simp [com_125.mat_100, Set.indicator_of_mem hμ]
          have e2 : (com_125.mat_100 p g μ : ℝ) = g μ := by simp [com_125.mat_100, Set.indicator_of_mem hμ]
          rw [e1, e2]
          have := h μ hμ
          have := hwb μ
          nlinarith
        · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
          positivity
    _ = _ := by
        rw [integral_add (height_bound_prod hg h_mem_990) (integrable_const _), integral_const, smul_eq_mul]
        simp only [NNReal.coe_mul]
        ring



theorem aggregate_projective_profiles_le {a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, nonnegative_function_family_bound n (a₁ w))
    (hc : ∀ w, nonnegative_function_family_bound n (c₁ w)) (m : ℕ) :
    Measurable (aggregate_projective_profiles N a₁ c₁ m) ∧ ∃ C : ℝ, ∀ μ ∈ ima_100 p, (aggregate_projective_profiles N a₁ c₁ m μ : ℝ) ≤ C := by
  choose Dua_101 h_le_6021 using fun w => (ha w).2.1
  choose Int_101 hBc using fun w => (hc w).2.1
  have hg := measurable_projective_family_weight_1 (N := N) (d := a₁ - c₁) m fun w => ((ha w).1 m).sub ((hc w).1 m)
  refine ⟨?_, ⟨∑ w ∈ N, ((Dua_101 w : ℝ) + Int_101 w), fun μ hμ => ?_⟩⟩
  · unfold aggregate_projective_profiles
    refine Measurable.indicator ?_ mea_101
    have hs : Measurable fun μ => ∑ v ∈ N, (a₁ v m μ + c₁ v m μ) :=
      Finset.measurable_sum N fun w _ => ((ha w).1 m).add ((hc w).1 m)
    exact (hs.sub hg).div_const 2
  · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_ofNat]
    have h1 : ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - projective_family_weight N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) ≤
        ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
    have h2 : ((∑ v ∈ N, (a₁ v m μ + c₁ v m μ) : ℝ≥0) : ℝ) ≤ ∑ w ∈ N, ((Dua_101 w : ℝ) + Int_101 w) := by
      push_cast
      exact Finset.sum_le_sum fun w _ => add_le_add (NNReal.coe_le_coe.2 (h_le_6021 w m μ))
        (NNReal.coe_le_coe.2 (hBc w m μ))
    have h3 : (0 : ℝ) ≤ ((((∑ v ∈ N, (a₁ v m μ + c₁ v m μ)) - projective_family_weight N (a₁ - c₁) m μ : ℝ≥0)) : ℝ) :=
      NNReal.coe_nonneg _
    linarith


end com_125.PrimeIntegrability_2
