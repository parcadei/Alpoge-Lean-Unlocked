module
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.BoundedParameterSetFamily_M14013
public import P.AggregateProfileBound_M90746
public import P.BoundedProjectiveResidueWeight_M44331
public import P.ExistsRescaledParameterBounds_M77223
public import P.ExistsExponentialCountingParameters_M52070
public import P.DenMulMatrixEqOne_M29024
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

private theorem dist_projective_residue_weight_le {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (ha' : nonnegative_function_family_bound n a') (hc' : nonnegative_function_family_bound n c') (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (projective_residue_weight S n a c E₁ E₂ v) (projective_residue_weight S n a' c' E₁ E₂ v) ≤ √(subspace_comparison p n a a') + √(subspace_comparison p n c c') := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  have h1 := dist_sq_filtration_sums S ha ha' hl.exists_level_three_translate
  have h2 := dist_sq_filtration_sums S hc hc' hl.snd
  unfold projective_residue_weight scaled_pair_sum
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem independent_projective_profile_estimate {A C : ℕ → ℝ → ℝ≥0} (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hCA : ∀ i, ∀ μ ∈ ima_100 p, C i μ ≤ A i μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Indep (exi_114 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v))
    (s : OnePoint (ZMod p)) :
    isi_100 (projective_residue_weight S n A C E₁ E₂ s ⊞₂ real_place_factor p N y s) ^ 2 = sum_100 p n A A + sum_100 p n C C + isi_100 (real_place_factor p N y s) ^ 2 := by
  have hfix : bou_100 Z (real_place_factor p N y s) := by
    refine PrimeResidueMeasure_1.finite_modification_preserves_boundedness (fun v wed_100 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] using hy w hw
  have combine_arithmetic_bounds : mem_polar_cone_1 (projective_residue_weight S n A C E₁ E₂ s) := by
    unfold projective_residue_weight scaled_pair_sum
    exact Pri_101.PrimeWeights.sum_mem_polar_cone_1 (equivariant_sum_filtration_increments S hA) (equivariant_sum_filtration_increments S hC) (uniformization_projective_transform (p := p) hE s).1
  have h_loc_1582 : bou_100 (exi_114 E₁ E₂) (projective_residue_weight S n A C E₁ E₂ s) := by
    have hu := (uniformization_projective_transform (p := p) hE s).1
    exact PrimeBilinearForms.exists_uniform_witt_bound_1 (bou_100.mono (ResidueMeasure_2.bounded_sum_filtration_increments_1 S hA (siegel_uniformization_1.exists_level_three_translate hu)) (PrimeSampling.projective_cases_observable_relation E₁ E₂ s).1)
      (bou_100.mono (ResidueMeasure_2.bounded_sum_filtration_increments_1 S hC (siegel_uniformization_1.snd hu)) (PrimeSampling.projective_cases_observable_relation E₁ E₂ s).2)
  have h0 : matrix_family_bilinear_form (projective_residue_weight S n A C E₁ E₂ s) (real_place_factor p N y s) = 0 := bilinear_form_eq_zero_of_indep int_109 combine_arithmetic_bounds h_loc_1582 hfix
  have hn : isi_100 (projective_residue_weight S n A C E₁ E₂ s) ^ 2 = sum_100 p n A A + sum_100 p n C C := by
    rw [← pairing_self_eq_norm_sq]
    exact modular_estimate_of_domination S hA hA hC hC hCA hCA hE s
  rw [MetricCone.norm_add_sq_1, h0, hn]
  ring

private theorem subspace_comparison_le_uniform_error {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ ima_100 p, |(a m μ : ℝ) - a' m μ| ≤ δ) : subspace_comparison p n a a' ≤ n * δ ^ 2 * (rea_101 p).real (ima_100 p) := by
  have hfin : IsFiniteMeasure (rea_101 p) := Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line
  have h_loc_18809 : MeasurableSet (ima_100 p) := mea_101
  have key : ∀ i, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a i)) (com_125.mat_100 p (a' i)) ≤ δ ^ 2 * (rea_101 p).real (ima_100 p) := by
    intro i
    unfold summable_on_cone_of_polynomial_bound
    have hle : ∀ μ, (((com_125.mat_100 p (a i) μ : ℝ≥0) : ℝ) - (com_125.mat_100 p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (ima_100 p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((com_125.mat_100 p (a i) μ : ℝ≥0) : ℝ) - (com_125.mat_100 p (a' i) μ : ℝ≥0)) ^ 2 ∂rea_101 p
        ≤ ∫ μ, (ima_100 p).indicator (fun _ => δ ^ 2) μ ∂rea_101 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator h_loc_18809) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (rea_101 p).real (ima_100 p) := by
          rw [integral_indicator_const _ h_loc_18809, smul_eq_mul, mul_comm]
  unfold subspace_comparison
  calc ∑ i ∈ Finset.range n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a i)) (com_125.mat_100 p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (rea_101 p).real (ima_100 p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (rea_101 p).real (ima_100 p) := by simp [mul_assoc]

theorem projective_interlacing_distance_bound (hW : pri_102) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, nonnegative_function_family_bound n (a v))
    (hc : ∀ v, nonnegative_function_family_bound n (c v)) (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    dist (real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) ^ 2 ≤ projective_pair_sum p n N a c := by
  obtain ⟨K, hK⟩ := exists_projective_perturbation_constant (N := N) hW ha hc hac
  set L : ℝ := (rea_101 p).real (ima_100 p) with hL
  set D : ℝ := dist (real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(projective_pair_sum p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ projective_pair_sum p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_loc_6669, pairwise_disjoint_1, hUc, -, hst, hint, h_loc_19040, -, hconst, -⟩ :=
      interlaced_profile_estimate (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, nonnegative_function_family_bound n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, nonnegative_function_family_bound n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, hlo_133, hnorm⟩ :=
      interlaced_projective_family_estimate S hW ha' hc' hint hk hE h_loc_6669 pairwise_disjoint_1 hUc (fun v _ m i => hconst v m i) int_109 hy
    have hUI : ∀ i, U i ⊆ ima_100 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_loc_3165⟩ := disjoint_family_estimate S hW hk hE h_loc_6669 pairwise_disjoint_1 hUI γ hγ hφ
    have exists_weighted_homogeneous_monic_relation := h_loc_3165 (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
    have height_bound_scaled_monomial := TranscendentalParameter.growth_superadditive_of_sum (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
      hsfin (projective_line_map_condition N y).fin
    have hn := hnorm s
    have H' : TranscendentalParameter.ExtremalGrowthParameter (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
        (projective_scalar_extension N fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := projective_line_map_condition N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have h_loc_1188 := H'.growth_sub_sq_le_sub_dist_sq hfin
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (s := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s), hlo_133 s] at h_loc_1188
    have hfd := TranscendentalParameter.controlled_differential_dist_le (theta_residue_extension S n N U γ φ E₁ E₂ ⊞₂ projective_scalar_extension N y)
      (projective_scalar_extension N fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)
    rw [hlo_133 s, projective_family_fiber] at hfd
    have h_loc_6109 : isi_100 (projective_scalar_extension N fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← projective_family_fiber, TranscendentalParameter.integrality_invariant_under_modification_1]
    rw [h_loc_6109] at h_loc_1188
    have height_linear_forms_le := independent_projective_weight_estimate S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE int_109 hy s
    rw [← aggregate_profile_inner_bound hW ha' hc' hint] at height_linear_forms_le
    have hA' := nonnegative_bound_combine (N := N) hW ha' hc' hint
    have hC' := aggregate_profile_bound (N := N) hW ha' hc' hint
    have hT' := independent_projective_profile_estimate S hA' hC' (fun i μ hμ => (aggregate_le_combined_weights (N := N) hW ha' hc' hint i μ hμ).1) hE int_109 hy s
    have h_loc_12056 : dist (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s) ^ 2 ≤ projective_pair_sum p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s)
          (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, h_loc_1188, height_linear_forms_le, hT', exists_weighted_homogeneous_monic_relation, height_bound_scaled_monomial, hn]
    obtain ⟨polynomial_height_condition_holds_8, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint h_loc_19040
    have h_loc_1940 : 0 ≤ projective_pair_sum p n N a c + K * δ := by
      have := abs_le.1 polynomial_height_condition_holds_8
      nlinarith [sq_nonneg (dist (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s))]
    refine ⟨?_, h_loc_1940⟩
    have d1 : dist (real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := TranscendentalParameter.controlled_differential_dist_le (projective_scalar_extension N fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (projective_scalar_extension N fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)
      rw [projective_family_fiber, projective_family_fiber] at h1
      have h2 := (projective_line_map_condition N fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v).dist_le_of_approx_minimizers H'
      rw [Finset.sum_map] at h2
      simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at h2
      refine h1.trans (h2.trans ?_)
      have nor_101 : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← nor_101]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (dist_projective_residue_weight_le S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (subspace_comparison_le_uniform_error fun m μ hμ => (h_loc_19040 v m μ hμ).1))
        (Real.sqrt_le_sqrt (subspace_comparison_le_uniform_error fun m μ hμ => (h_loc_19040 v m μ hμ).2))
    have d2 : dist (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s) ≤
          √(projective_pair_sum p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (h_loc_12056.trans (by linarith [(abs_le.1 polynomial_height_condition_holds_8).2]))
    have d3 : dist (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s)
        (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s) ≤ 2 * √(K * δ) := by
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (dist_projective_residue_weight_le S hA' hC' (nonnegative_bound_combine hW ha hc hac) (aggregate_profile_bound hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (real_place_factor p N (fun v => projective_residue_weight S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (projective_residue_weight S n (combine_point_weights N a' c') (aggregate_projective_profiles N a' c') E₁ E₂ s ⊞₂ real_place_factor p N y s)
      (projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ s ⊞₂ real_place_factor p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have exi_115 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ projective_pair_sum p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (projective_pair_sum p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim exi_115

end com_125.Cone
