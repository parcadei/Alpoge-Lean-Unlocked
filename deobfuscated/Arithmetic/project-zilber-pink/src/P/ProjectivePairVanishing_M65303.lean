module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.DisjointFamilyEstimate_M10878
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.ThetaIntervalEstimate_M67300
public import P.ProjectiveResidueFormBound_M04298
public import P.FamilyBoundSmul_M43210
public import P.BoundedProjectiveResidueWeight_M44331
public import P.ConstantFamilySum_M37162
public import P.GrowthFiltrationInsert_M03636
public import P.FamilyBoundAdd_M30296
public import P.CoefficientBoundLeOfTranscendental_M81145
public import P.ExistsExponentialCountingParameters_M52070
public import P.ProjectiveEstimateOfNotMem_M89323

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform
open com_125.Cone.PrimeMoments com_125.Cone.PrimeIntegrals_2 com_125.PrimeIntegrability_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : characteristic_locus → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : characteristic_locus → ZMod (p ^ n)}

def theta_pair_extension (S : DerivationEmbeddingInvariance D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) : scalar_extension_condition_1 p W.M :=
  projective_scalar_extension N fun w => projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def projective_weight_sum_1 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (projective_family_weight N (a - c) m))

theorem projective_pair_vanishing_1 (hW : pri_102) (ha : ∀ w, nonnegative_function_family_bound n (a w)) (hc : ∀ w, nonnegative_function_family_bound n (c w))
    (hac : ∀ w m, ∀ μ ∈ ima_100 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (h_le_6141 : projective_pair_sum p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (int_109 : Indep (exi_114 E₁ E₂) Z) (hy₀ : mem_polar_cone_1 y₀ ∧ bou_100 Z y₀) (wed_100 : v ∉ N) (hF : projective_direction_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : characteristic_locus → Δ'} (hZ' : Indep L Z') :
    t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a c) +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a - c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) +
        N.card * t * matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) y₀ - 3 * t * projective_weight_sum_1 p n N a c / (N.card - 2) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • witt_lift_matrix_condition W (exi_114 L Z')) (theta_pair_extension S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨preserves_product_and_polynomial, h_loc_8746⟩ := projective_estimate_of_not_mem S (y₀ := y₀) hW ha hc hac hk hE wed_100 hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a c) +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a - c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) +
        N.card * t * matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) y₀ - 3 * t * projective_weight_sum_1 p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := projective_line_map_condition N fun w => projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : theta_pair_extension S n N a c y₀ E₁ E₂ = projective_scalar_extension N fun w => projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := projective_scalar_extension N fun w => projective_residue_weight S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with h_arg_10915
  set x := t • witt_lift_matrix_condition W (exi_114 L Z') with h_arg_1444
  have hs : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v ∉ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := (Finset.mem_map' _).not.mpr wed_100
  have hfh : h.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        real_place_factor p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [h_arg_10915, projective_family_fiber]
    have hw := projective_interlacing_distance_bound S hW ha hc hac hk hE int_109 (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [h_le_6141] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := real_place_factor p N (fun v => projective_residue_weight S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := projective_residue_weight S n (combine_point_weights N a c) (aggregate_projective_profiles N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ real_place_factor p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, hlo_118⟩ : ∃ R, R = √(2 * n * (rea_101 p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (preserves_product_and_polynomial * δ + (isi_100 h + cc * δ) * (cc * δ) +
      isi_100 x * (√(cc * δ * (2 * isi_100 h + cc * δ)) + cc * δ)) ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_loc_6669, pairwise_disjoint_1, hUc, hlo, hst, hint, nonvanishing_on_closed_ball_of_frequently, -, hconst, -⟩ :=
      interlaced_profile_estimate hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, nonnegative_function_family_bound n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, nonnegative_function_family_bound n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, weight_difference_bound, hfin, hlo_133, h_loc_6445⟩ := interlaced_projective_family_estimate S hW ha' hc' hint hk hE h_loc_6669 pairwise_disjoint_1 hUc
      (fun v _ m i => hconst v m i) int_109 (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ ima_100 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_loc_3165⟩ := disjoint_family_estimate S hW hk hE h_loc_6669 pairwise_disjoint_1 hUI γ hγ hφ
    have shear_error_le_max := h_loc_8746 δ hδ hδ1 ι U a' c' γ φ h_loc_6669 pairwise_disjoint_1 hUc hlo hst hint nonvanishing_on_closed_ball_of_frequently hγ hφ weight_difference_bound
    have H' := projective_line_map_condition N fun w => projective_residue_weight S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' h_loc_6445
    set h' := projective_scalar_extension N fun w => projective_residue_weight S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with h_arg_5729
    set η := theta_residue_extension S n N U γ φ E₁ E₂ ⊞₂ projective_scalar_extension N fun _ => y₀ with h_arg_14563
    have hA : isi_100 η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x (theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) +
          matrix_family_bilinear_form x (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + matrix_family_bilinear_form x ((N.card : ℝ≥0) • y₀)) ≤
        TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v =>
          projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
            (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) η + TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x η := by
      have h1 := h_loc_6445 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_loc_3165 (insert (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))) (Function.update (fun v =>
        projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x)
      have h3 := TranscendentalParameter.growth_superadditive_of_sum (insert (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))) (Function.update (fun v =>
        projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x) hsfin (projective_line_map_condition N fun _ => y₀).fin
      simp only [growth_filtration_insert hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [constant_family_sum, TranscendentalParameter.single_depth_eq_pairing] at h3
      rw [TranscendentalParameter.single_depth_eq_pairing] at h2
      rw [constant_family_sum] at h1
      rw [← TranscendentalParameter.integrality_invariant_under_modification_1 η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_arg_14563,
        hlo_133 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [constant_family_sum]
      linarith
    have hD : isi_100 η ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v =>
        projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) η := by
      have h1 := h_loc_6445 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_loc_3165 (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v =>
        projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀)
      have h3 := TranscendentalParameter.growth_superadditive_of_sum (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v =>
        projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) hsfin (projective_line_map_condition N fun _ => y₀).fin
      rw [← TranscendentalParameter.integrality_invariant_under_modification_1 η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_arg_14563,
        hlo_133 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p),
        dist (projective_residue_weight S n (a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀)
          (projective_residue_weight S n (a' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (c' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) E₁ E₂
          (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
      have := projective_weight_error_bound S (N := N) ha hc ha' hc' hE hδ.le nonvanishing_on_closed_ball_of_frequently y₀
      rw [hlo_118]
      exact this
    have hρ : dist (h.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, h_arg_14563, hlo_133 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero, hlo_118]
      exact interlaced_family_comparison S hW ha hc hac ha' hc' hint hE hδ.le nonvanishing_on_closed_ball_of_frequently _
    have hcon := padic_projective_point_estimate (h := h) H' hfin (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x hA
    have hdi := padic_transcendental_parameter_bound H H' hfin hD
    have h_loc_12741 := H.dist_le_of_approx_minimizers H'
    beta_reduce at hdi h_loc_12741
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have h_loc_5131 : 0 ≤ R := hlo_118 ▸ Real.sqrt_nonneg _
    have h_le_6533 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have h_lt_505 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have h_loc_16871 : 0 ≤ cc * δ := by rw [he]; positivity
    have h_loc_13935 : isi_100 η ≤ isi_100 h + R * (2 * N.card * δ) ∧ isi_100 h ≤ isi_100 η + R * (2 * N.card * δ) := by
      rw [← TranscendentalParameter.integrality_invariant_under_modification_1 η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← TranscendentalParameter.integrality_invariant_under_modification_1 h (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have matrix_submodule_bound_combined := dist_comm (h.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold MetricCone.isi_100
      constructor <;> linarith
    have h_le_2727 : isi_100 h' ≤ isi_100 h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have matrix_submodule_bound_combined := dist_comm h h'
      unfold MetricCone.isi_100
      linarith
    have d1 : isi_100 h' - isi_100 η ≤ cc * δ := by rw [he]; linarith [h_loc_13935.2]
    have mul_vec_eq_zero_of_det_ne_zero : isi_100 h' ^ 2 - isi_100 η ^ 2 ≤ cc * δ * (2 * isi_100 h + cc * δ) := by
      have d2 : 0 ≤ isi_100 h' + isi_100 η := add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
      have d3 : isi_100 h' + isi_100 η ≤ 2 * isi_100 h + cc * δ := by rw [he]; linarith [h_loc_13935.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 h_loc_16871]
    have determinant_product_equations_of_pos := Real.sqrt_le_sqrt mul_vec_eq_zero_of_det_ne_zero
    have det_102 : dist η h ≤ √(cc * δ * (2 * isi_100 h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_left det_102 (matrix_norm_nonneg x)
    have inv_seven_mem_valuation_subring : isi_100 η * (isi_100 h' - isi_100 η) ≤ (isi_100 h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (matrix_norm_nonneg η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [h_loc_13935.1]) h_loc_16871)
    have hgs : projective_profile_pairing p n N a c = projective_weight_sum_1 p n N a c := rfl
    rw [hgs] at shear_error_le_max
    linarith only [hcon, shear_error_le_max, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring, hT]
  have hc : Continuous fun δ : ℝ => T - (preserves_product_and_polynomial * δ + (isi_100 h + cc * δ) * (cc * δ) +
      isi_100 x * (√(cc * δ * (2 * isi_100 h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (preserves_product_and_polynomial * δ + (isi_100 h + cc * δ) * (cc * δ) +
      isi_100 x * (√(cc * δ * (2 * isi_100 h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end com_125.Cone
