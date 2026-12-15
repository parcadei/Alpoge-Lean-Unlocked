module

public import P.UniformizationRowSum_M01645
public import P.ConeOfNonnegativeFamily_M90789
public import P.DistLeOfObservableFamilyClose_M80661
public import P.FinsetSumCharacterCongr_M50030
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.FiniteCoordinateProjectionDependsOn_M61418
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem uniform_coordinate_3 {F : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) (α : σ) :
    siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

theorem family_equivalence_error_bound {s : ℕ → ℝ → ℝ≥0} (hs : nonnegative_function_family_bound n s) {u u₀ : (characteristic_locus → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, siegel_uniformization_1 E → bou_100 E (u E))
    (hle : observable_family_close δ u fun E => homogeneous_mem_span_of_degree_gt S n (fun _ => s) E)
    (h_mem_1062 : Eqv u₀) (hc₀ : ∀ E, siegel_uniformization_1 E → exi_148 (u₀ E) = 0) (hN₀ : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (u₀ E))
    (hf₀ : ∀ E, siegel_uniformization_1 E → bou_100 E (u₀ E)) (hd₀ : ∀ E, siegel_uniformization_1 E → dist (u E) (u₀ E) ≤ δ₀)
    {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (u E) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) (witt_lift_matrix_condition W V) + (δ + 3 * δ₀) * isi_100 (witt_lift_matrix_condition W V) := by
  clear hu hfix h_mem_1062 hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_loc_1402 : DependsOn (exi_114 E V) ((I₁ ∪ I₂ : Finset prime_measure_index) : Set prime_measure_index) :=
    FiniteMeasureModels.depends_on_pair_union hI₁ hI₂
  obtain ⟨C, J, h_loc_5449, hC, h_le_3681⟩ := finsupp_dual_coordinate_relation (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_loc_21180 : DependsOn C (J : Set prime_measure_index) := FiniteMeasureModels.depends_on_of_finite_support h_le_3681
  have h_loc_12679 : Indep C (exi_114 E V) := indep_of_disjoint_supports h_loc_21180 h_loc_1402 h_loc_5449.symm
  have hCE : Indep C E :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.observable_relation_prime_power_zero_one E V)
  have h_loc_16063 : Indep C V :=
    h_loc_12679.mono (FiniteMeasureModels.random_variable_relation_refl C) (FiniteMeasureModels.coordinate_pair_relation E V)
  have h_loc_8149 : siegel_uniformization_1 (exi_114 C E) := uniform_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_arg_14139⟩ : ∃ A : characteristic_locus → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : siegel_uniformization_1 (exi_114 A C) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_8149.swap (fun c => -c)
    rw [h_arg_14139]
    simpa only [sub_eq_add_neg] using h
  have hCA : siegel_uniformization_1 (exi_114 C A) := hAC.swap
  have hA : siegel_uniformization_1 A := hAC.exists_level_three_translate
  have h_loc_1434 : Indep A C := hAC.alg_100
  have h_loc_11892 : Indep E C := hCE.symm
  have h_loc_9647 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_arg_14139]
    exact sub_add_cancel (E ω) (C ω)
  have h_loc_24948 : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [h_arg_14139]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, nonnegative_function_family_bound n s := fun _ => hs
  have hNB := equivariant_of_nonnegative_bounds S hB
  have h_loc_20674 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) := hNB.preserved_under_nonneg_shift A hA
  have h_loc_2878 : bou_100 A (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) := bounded_parameter_of_uniform S hB hA
  have h_loc_20533 : mem_polar_cone_1 (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) := hNB.preserved_under_nonneg_shift E hE
  have h_loc_18693 : bou_100 E (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) := bounded_parameter_of_uniform S hB hE
  have h_le_6571 : bou_100 V (witt_lift_matrix_condition W V) := bounded_parameter_set_of_loc ⟨I₂, hI₂⟩
  have h_loc_10562 : mem_polar_cone_1 (u₀ C) := hN₀ C hC
  have hfC : bou_100 C (u₀ C) := hf₀ C hC
  have h_mem_2065 : bou_100 C (ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have h_subset_126 : 0 ≤ isi_100 (witt_lift_matrix_condition W V) := MetricCone.matrix_norm_nonneg (witt_lift_matrix_condition W V)
  have hpos : 0 ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) := by
    rw [MetricCone.matrix_family_pairing_comm]
    show 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W V) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => sum_filtration_increments S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_bilinear_form_le (witt_lift_matrix_condition W V) Finset.univ _)
    rw [MetricCone.matrix_family_pairing_comm]
    exact pairing_increments_nonneg S hs (uniform_coordinate_3 hA α) (h_le_6571.parameter_condition_of_local ⟨I₂, hI₂⟩)
  have h1 : matrix_family_bilinear_form (u E) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) := by
    have hb := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition W V) (u E) (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (u E), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A),
      MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hb
    linarith
  have h2 : matrix_family_bilinear_form (u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) + δ * isi_100 (witt_lift_matrix_condition W V) := by
    have hd : dist (u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [h_loc_24948] at h
      exact h
    have hl := MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition W V) (u E ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
      (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_subset_126
    linarith
  have h2' : matrix_family_bilinear_form (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) + δ₀ * isi_100 (witt_lift_matrix_condition W V) := by
    have hd : dist (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) ≤ δ₀ := by
      have h := MetricCone.dist_translate_scaled_sum (u C) (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (u₀ C) (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition W V) (u C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
      (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_subset_126
    linarith
  have h0 : matrix_family_bilinear_form (ρ • witt_lift_matrix_condition W C) (witt_lift_matrix_condition W V) = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_16063 (mem_polar_cone_1.smul (mem_polar_cone_of_local hC.1) ρ) h_mem_2065 h_le_6571
  have h3 : matrix_family_bilinear_form (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (witt_lift_matrix_condition W V) ≤
      matrix_family_bilinear_form ((u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) ⊞₂ ρ • witt_lift_matrix_condition W C) (witt_lift_matrix_condition W V) := by
    have hb := MetricCone.pairing_box_add_of_opposite (witt_lift_matrix_condition W V) (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) (ρ • witt_lift_matrix_condition W C)
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V) (ρ • witt_lift_matrix_condition W C),
      MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ homogeneous_mem_span_of_degree_gt S n (fun _ => s) A) ⊞₂ ρ • witt_lift_matrix_condition W C =
      u₀ C ⊞₂ (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    rw [MetricCone.binary_sum_comm (u₀ C) (homogeneous_mem_span_of_degree_gt S n (fun _ => s) A), ← (indep_dist_and_assoc h_loc_1434 h_loc_20674 h_loc_2878 hfC h_mem_2065).2]
    exact ModularMeasure_3.independent_parameter_bound h_loc_1434 h_loc_20674 h_loc_2878 hfC h_mem_2065
  have e2 : homogeneous_mem_span_of_degree_gt S n (fun _ => s) A ⊞₂ ρ • witt_lift_matrix_condition W C = homogeneous_mem_span_of_degree_gt S n (fun _ => s) E ⊞₂ ρ • witt_lift_matrix_condition W C := by
    have h := family_le_scaled_matrix S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [h_loc_9647] at h
    exact h.symm
  have spe_100 : u₀ C ⊞₂ (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E ⊞₂ ρ • witt_lift_matrix_condition W C) =
      homogeneous_mem_span_of_degree_gt S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • witt_lift_matrix_condition W C) :=
    (ModularMeasure_3.independent_parameter_bound h_loc_11892 h_loc_20533 h_loc_18693 hfC h_mem_2065).symm
  have h_le_5388 : witt_lift_matrix_condition W C = witt_lift_matrix_condition W (fin_110 J) :=
    (FilteredNilpotentGenerators.Is.top h_le_3681).symm.trans
      (FilteredNilpotentGenerators.Is.top ((FiniteMeasureModels.is_iff_ker_eq).2 (ker_finite_coordinate_projection J)))
  have hX : mem_polar_cone_1 (u₀ C ⊞₂ ρ • witt_lift_matrix_condition W C) := by
    have hk := supported_on_variables.the_104 (W := W) (hfC.supported_on_of_depends_on h_loc_21180)
    have h_loc_4997 : is_admissible_point (witt_lift_matrix_condition W (fin_110 J)) :=
      ⟨J, (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection J)).supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)⟩
    have h := (polar_cone_add_smul_pair (finite_coordinate_compatible_pair J) ⟨mem_polar_cone_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J), h_loc_4997⟩
      ⟨FiniteWeights_1.finite_coordinate_mem_polar J, ⟨J, FiniteWeights_1.supported_on_finite_coordinates J⟩⟩ h_loc_10562 hk ρ).1
    rw [h_le_5388]
    exact h
  have h_loc_17986 : bou_100 C (u₀ C ⊞₂ ρ • witt_lift_matrix_condition W C) := ModularMeasure_3.exists_uniform_witt_bound_1 hfC h_mem_2065
  have h5 : matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • witt_lift_matrix_condition W C)) (witt_lift_matrix_condition W V) =
      matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ => s) E) (witt_lift_matrix_condition W V) := by
    rw [MetricCone.binary_sum_comm]
    exact PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_12679 hX h_loc_17986 (h_loc_18693.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one E V))
      (h_le_6571.mono (FiniteMeasureModels.coordinate_pair_relation E V))
  rw [e1, e2, spe_100, h5] at h3
  have height_bound_prod : 0 ≤ δ₀ * isi_100 (witt_lift_matrix_condition W V) := mul_nonneg hδ₀ h_subset_126
  have hsplit : (δ + 3 * δ₀) * isi_100 (witt_lift_matrix_condition W V) = δ * isi_100 (witt_lift_matrix_condition W V) + δ₀ * isi_100 (witt_lift_matrix_condition W V) + 2 * (δ₀ * isi_100 (witt_lift_matrix_condition W V)) := by
    ring
  rw [hsplit]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate
