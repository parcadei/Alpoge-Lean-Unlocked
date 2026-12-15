module

public import P.MemGluedImageIff_M64867
public import P.InfStepLeSumStep_M77897
public import P.BoundedFiltration_M26432

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M)

theorem homogeneous_elimination_of_adjoint_difference (y : M.F) : HomogeneousEliminationData c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) := (c.adj_100.filtration_split_iff _).1 fun _ => c.filtration_pair_compatibility _

theorem filtration_condition_box (y : M.F) : Mri_100.weighted_witt_matrix_condition c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') :=
  (c.adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.box c.adj_100 (homogeneous_elimination_of_adjoint_difference c y) (elimination_data_of_sum_eq_zero (swap c).adj_100).symm)

theorem adjoint_preserves_filtration {y : M.F} {S : ℕ} (hy : is_bounded_integral_filtration y S) : is_bounded_integral_filtration (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) S :=
  ⟨fun a => congrArg (c.submodule_value_eq_limit Unit) (hy.1 a), (congrArg (c.submodule_value_eq_limit Unit) hy.2.1).trans (c.submodule_limit_top _),
    (congrArg (c.submodule_value_eq_limit Unit) hy.2.2).trans (c.submodule_limit_bot _)⟩

private theorem bounded_ratio_of_compatible_filtration {U : M.Sub Unit} (hU : Mri_100.filtration_pair_compatible_1 c.z c.z' U) :
    Fin_101.eta_100 (M := M) (exists_nearby_value_with_bounded_finset 𝔟 g c ⊓ U) ≤ Fin_101.eta_100 (M := M) (𝔟.matrix_action_value g c ⊓ U) := by
  rw [← (swap c).limit_submodule_measure_eq, swap_submodule_value]
  refine Fin_101.ratio_multiplier_mono (le_inf ((swap c).monotone_submodule_value _ inf_le_left) ?_)
  exact ((swap c).monotone_submodule_value _ inf_le_right).trans ((swap c).compatible_submodule_fixed (pair_compatible_swap_iff.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem transition_increment_one (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + 1)) = 𝔟.exi_111 := by
  rw [← zero_locus_rank_eq 𝔟 hg c, ← lead_eq_zero_locus_estimate 𝔟 hg h₀ h₁, lead_measure_eq_sub (matrix_index_le_uniform_bound _ _), valuation_bound_of_derivation_stability, inf_assoc,
    inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone _) _ _), valuation_bound_of_derivation_stability]

private theorem transition_increment_mul_rank (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + D)) = D * 𝔟.exi_111 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := transition_increment_one hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem eventually_exists_ratio_multiplier (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n N) -
        Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ≤
      Fin_101.eta_100 (M := M) (𝔟.matrix_action_value g c ⊓ optional_place_transition (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') (L - N)) := by
  have local_sq_error_cutoff_estimate := lead_measure_eq_sub (S := valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone _) _ _)] at local_sq_error_cutoff_estimate
  rw [← local_sq_error_cutoff_estimate]
  refine (Fin_101.ratio_multiplier_mono (le_inf ?_ ?_)).trans (bounded_ratio_of_compatible_filtration 𝔟 c (filtration_condition_box c y _))
  · exact (variable_condition_monotone (inf_le_inf_right _ inf_le_left)).trans (lead_eq_zero_locus_estimate 𝔟 hg h₀ h₁).le
  · refine le_of_test_set_subset fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := Mri_100.inf_step_le_sum_step_1 (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact complexity_bound_mono box (mem_inf_iff_2.2 ⟨matrix_mul_mem_bounded_submodule (mem_exp_cover_of_bounds.1 hx.1.2 i) (mem_exp_cover_of_bounds.1 hx.2 i), transition_denominator_bound c _ _⟩)

omit hg in
private theorem factorization_bound_mono {y y' : M.F} {S S' : ℕ} (hy : is_bounded_integral_filtration y S) (hy' : is_bounded_integral_filtration y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : exists_group_factorization (optional_place_transition y) n N ≤ exists_group_factorization (optional_place_transition y') n N' := factorization_bound_mono_1 fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [transition_eq_bot_of_lt_index hy hi]; exact bot_le
  · rw [transition_eq_top_of_le_neg hy' (by omega)]; exact le_top

theorem action_filtration_estimate {y : M.F} {S : ℕ} (hy : is_bounded_integral_filtration y S) :
    𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g (2 * L) L ⊓ exists_group_factorization (optional_place_transition c.z) (2 * L) (L - D + i))
  have first : F 0 = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g (2 * L) L) :=
    congrArg Fin_101.eta_100 (inf_eq_left.2 ((matrix_index_le_uniform_bound _ _).trans (factorization_bound_mono hy c.int (by omega))))
  have last : F (2 * D) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, valuation_bound_of_derivation_stability]
    rw [inf_assoc, inf_eq_right.2 (factorization_bound_mono c.int hy (by omega))]
  have filtration_sum_translate : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      Fin_101.eta_100 (M := M) (𝔟.matrix_action_value g c ⊓ (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step_of_eq_int _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact eventually_exists_ratio_multiplier hg 𝔟 c y (by omega) (by omega)
  have steps := transition_increment_mul_rank hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := is_bounded_integral_filtration.bilinear_form_add_eq_sum (hD ▸ (adjoint_preserves_filtration c hy).box c.is_integral_of_jet_coordinates) (𝔟.matrix_action_value g c)
  rw [multiplier_eq_minor_criterion hg] at total
  rw [𝔟.estimate_eq_of_bounded_filtration hg (hy.mono (R' := L) (by omega)), 𝔟.estimate_eq_of_bounded_filtration hg (c.int.mono (R' := L) (by omega)),
    SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.matrix_action_weight, integral_basis_eq_factorization, integral_basis_eq_factorization]
  simp only [valuation_bound_of_derivation_stability] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem weight_sub_le_sqrt_rank_mul_dist (y y' : M.F) : 𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g y' ≤ √𝔟.exi_111 * dist y y' := by
  have hr : 0 ≤ 𝔟.exi_111 := zero_locus_rank_eq 𝔟 hg ⟨0, 0, 0, box_zero_eq_top 0, is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩ ▸ Fin_101.subspace_measure_nonneg_1 _
  refine le_of_tendsto ((𝔟.tendsto_single_depth_weight hg y).sub (𝔟.tendsto_single_depth_weight hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) * dist (subspace_complexity_filtration y q) (subspace_complexity_filtration y' q) = √𝔟.exi_111 * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (matrix_norm_nonneg _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, Mri_100.sq_eq_val, Fin_101.val_eq_ratio_multiplier, 𝔟.rank_glued_eq_mul hg, dist_subspace_filtration_sq, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration y' q)]
  exact pairing_sub_le_dist_mul_norm _ _ _

private theorem continuous_depth_estimate : Continuous (𝔟.estimate_of_single_depth_weight g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.exi_111 fun y y' => sub_le_iff_le_add'.1 (weight_sub_le_sqrt_rank_mul_dist hg 𝔟 y y')).continuous

private theorem interval_integrable_modular_weight (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.estimate_of_single_depth_weight g ((x.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.single_depth_estimate_mono hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem modular_transition_weight_bound (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_bounded_integral_filtration (((y.prime_weight_bound_of_uniform_estimate A).represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.prime_weight_bound_of_uniform_estimate A).represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos).step m = (y.prime_weight_bound_of_uniform_estimate A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, Mri_100.truncated_filtration_step, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, Mri_100.truncated_filtration_step, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem residual_bilinear_pairing_identity (y : M.F) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') =
    (SaturatedSiegelFamilyData.const (𝔟.matrix_action_value g c)).estimate_of_single_depth_weight g (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) c.z' := by
  rw [SaturatedSiegelFamilyData.residual_bilinear_identity hg]
  exact HomogeneousEliminationData.pairing_box_add_of_opposite (swap c).adj_100 (homogeneous_elimination_of_adjoint_difference c y).symm (HomogeneousEliminationData.symm (matrix_action_filtration_compatible 𝔟 g c))

private theorem scaled_action_pairing_estimate (y : M.F) (A : ℕ) :
    𝔟.estimate_of_single_depth_weight g (y.prime_weight_bound_of_uniform_estimate A) - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A) ⊞₂ c.z') := by
  have int := interval_integrable_modular_weight hg (SaturatedSiegelFamilyData.const (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (interval_integrable_modular_weight hg 𝔟 (y.prime_weight_bound_of_uniform_estimate A))
    (int.add (intervalIntegrable_const (c := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) c.z' + 𝔟.estimate_of_single_depth_weight g c.z))) fun θ hθ => by
      have := action_filtration_estimate hg 𝔟 c (modular_transition_weight_bound y A hθ)
      rw [residual_bilinear_pairing_identity hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← SaturatedSiegelFamilyData.depth_weight_eq_interval_integral hg,
    ← SaturatedSiegelFamilyData.depth_weight_eq_interval_integral hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [residual_bilinear_pairing_identity hg]
  linarith

theorem transformed_action_estimate (y : M.F) :
    𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.prime_weight_bound_of_uniform_estimate A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using Mri_100.tendsto_dist_approx_zero y)
  have transfer_invariant_valuation_predicate : Continuous c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit :=
    (Mri_100.lipschitz_with_one_pullback _ (c.siegel_value_le_of_polynomial_map.rank_transport_eq Unit) (c.siegel_value_le_of_polynomial_map.top_valuation_decomposition Unit)).continuous
  have right : Continuous fun y => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') :=
    continuous_bilinear_form_1.comp (continuous_const.prodMk (continuous_pair_add.comp (transfer_invariant_valuation_predicate.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_depth_estimate hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (scaled_action_pairing_estimate hg 𝔟 c y)

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
