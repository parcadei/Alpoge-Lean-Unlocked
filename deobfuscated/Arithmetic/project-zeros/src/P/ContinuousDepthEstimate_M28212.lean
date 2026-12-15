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

theorem homogeneous_elimination_of_adjoint_difference (y : M.F) : HomogeneousEliminationData c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) :=
  c.adj_100.weighted_condition_iff_elimination.1 fun a => by rw [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]; exact c.filtration_pair_compatibility _

theorem filtration_condition_box (y : M.F) : Mri_100.weighted_witt_matrix_condition c.z c.z' (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') :=
  c.adj_100.weighted_matrix_condition_add_2 (c.adj_100.weighted_condition_iff_elimination.2 (homogeneous_elimination_of_adjoint_difference c y)) c.adj_100.weighted_matrix_self

theorem adjoint_preserves_filtration {y : M.F} {S : ℕ} (hy : is_bounded_integral_filtration y S) : is_bounded_integral_filtration (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.siegel_value_le_of_polynomial_map.top_valuation_decomposition Unit
  · rw [hy.2.2]; exact c.submodule_limit_bot Unit

variable {n : ℕ} {N L : ℤ}

private theorem bounded_ratio_of_compatible_filtration {U : M.Sub Unit} (hU : Mri_100.filtration_pair_compatible_1 c.z c.z' U) :
    Fin_101.eta_100 (M := M) (exists_nearby_value_with_bounded_finset 𝔟 g c ⊓ U) ≤ Fin_101.eta_100 (M := M) (𝔟.matrix_action_value g c ⊓ U) := by
  rw [← (swap c).limit_submodule_measure_eq Unit, swap_submodule_value]
  refine Fin_101.ratio_multiplier_mono (le_inf ((swap c).monotone_submodule_value Unit inf_le_left) ?_)
  exact ((swap c).monotone_submodule_value Unit inf_le_right).trans ((swap c).compatible_submodule_fixed (pair_compatible_swap_iff.2 hU)).le

omit hg in
private theorem factorization_bound_mono {y y' : M.F} {S S' : ℕ} (hy : is_bounded_integral_filtration y S) (hy' : is_bounded_integral_filtration y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : exists_group_factorization (optional_place_transition y) n N ≤ exists_group_factorization (optional_place_transition y') n N' :=
  factorization_bound_mono_1 fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [transition_eq_top_of_le_neg hy' h']; exact le_top
    · rw [transition_eq_bot_of_lt_index hy (by omega)]; exact bot_le

include hg

private theorem transition_increment_one (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + 1)) = 𝔟.exi_111 := by
  have e : valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1) = valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + 1) := by
    rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, inf_assoc, inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone _) n N)]
  rw [← e, ← lead_measure_eq_sub (matrix_index_le_uniform_bound 𝔟 _), lead_eq_zero_locus_estimate 𝔟 hg h₀ h₁, zero_locus_rank_eq 𝔟 hg]

private theorem transition_increment_mul_rank (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + D)) = D * 𝔟.exi_111 := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [transition_increment_one hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem eventually_exists_ratio_multiplier (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n N) -
        Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ≤
      Fin_101.eta_100 (M := M) (𝔟.matrix_action_value g c ⊓ optional_place_transition (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') (L - N)) := by
  have hY : valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g n L ⊓ exists_group_factorization (optional_place_transition c.z) n N ≤ exists_group_factorization (optional_place_transition c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone _) n N), ← inf_assoc, ← lead_measure_eq_sub hY]
  refine (Fin_101.ratio_multiplier_mono (le_inf ?_ ?_)).trans (bounded_ratio_of_compatible_filtration 𝔟 c (filtration_condition_box c y _))
  · rw [← lead_eq_zero_locus_estimate 𝔟 hg h₀ h₁]
    exact variable_condition_monotone (inf_le_inf_right _ inf_le_left)
  · refine int_102.Sub.le_of_test_set_subset fun v wed_100 => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hY).1 wed_100
    have hy := mem_exp_cover_of_bounds.1 ((inf_le_left.trans (matrix_index_le_uniform_bound 𝔟 (optional_place_transition y))) hx)
    have hz := mem_exp_cover_of_bounds.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := Mri_100.inf_step_le_sum_step_1 (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact int_102.Sub.complexity_bound_mono h ⟨matrix_mul_mem_bounded_submodule (hy i) (hz i), transition_denominator_bound c _ _⟩

theorem action_filtration_estimate {y : M.F} {S : ℕ} (hy : is_bounded_integral_filtration y S) :
    𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.matrix_action_value g c
  set w := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z'
  have hw : is_bounded_integral_filtration w D := ((adjoint_preserves_filtration c hy).box c.is_integral_of_jet_coordinates).mono (by omega)
  have local_weight_eq_mul_of_rank_eq : ∀ {x : M.F} {P : ℕ}, is_bounded_integral_filtration x P → P ≤ T →
      𝔟.estimate_of_single_depth_weight g x = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition x) g (2 * T) T) - T * 𝔟.exi_111 := fun hx hP => by
    rw [SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration hg 𝔟 (hx.mono hP), SaturatedSiegelFamilyData.matrix_action_weight, integral_basis_eq_factorization]; rfl
  rw [local_weight_eq_mul_of_rank_eq hy (by omega), local_weight_eq_mul_of_rank_eq c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    Fin_101.eta_100 (M := M) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g (2 * T) T ⊓ exists_group_factorization (optional_place_transition c.z) (2 * T) ((T : ℤ) - D + k))
  have pair_eq_code_of_equality : f 0 = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((matrix_index_le_uniform_bound 𝔟 (optional_place_transition y)).trans
      (factorization_bound_mono hy c.int (N := T) (N' := T - D) (by omega)))]
  have specialize_bivariate_coeffs_2 : f (2 * D) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (2 * T) (T + D)) := by
    simp only [f, valuation_bound_of_derivation_stability]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (factorization_bound_mono c.int hy (by omega))]
  have linear_functional_bound_of_thresholds : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ Fin_101.eta_100 (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := eventually_exists_ratio_multiplier hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [optional_place_transition, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum linear_functional_bound_of_thresholds
  have h_loc_24892 := hw.bilinear_form_add_eq_sum φ
  rw [Finset.sum_range_sub', pair_eq_code_of_equality, specialize_bivariate_coeffs_2] at sum
  rw [multiplier_eq_minor_criterion hg] at h_loc_24892
  linarith [transition_increment_mul_rank hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem weight_sub_le_sqrt_rank_mul_dist (y y' : M.F) : 𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g y' ≤ √𝔟.exi_111 * dist y y' := by
  refine le_of_tendsto ((SaturatedSiegelFamilyData.tendsto_single_depth_weight hg 𝔟 y).sub (SaturatedSiegelFamilyData.tendsto_single_depth_weight hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) = √(q * 𝔟.exi_111) := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), Mri_100.sq_eq_val, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 hg]
  have hb : dist (subspace_complexity_filtration y q) (subspace_complexity_filtration y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, dist_subspace_filtration_sq, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) (subspace_complexity_filtration y q) (subspace_complexity_filtration y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, matrix_family_pairing_comm, matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top _) (subspace_complexity_filtration y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem single_depth_transition (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.estimate_of_single_depth_weight g ((x.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) :=
  fun θ θ' h => SaturatedSiegelFamilyData.single_depth_estimate_mono hg 𝔟 fun a => by
    simp only [Mri_100.rounded_filtration_step, Mri_100.shift_step]
    exact x.anti (by linarith)

omit hg in
private theorem modular_transition_one_zero (x : M.F) (θ : ℝ) :
    c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit ((x.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) =
      ((c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x).represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos := by
  ext a
  simp only [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1, Mri_100.rounded_filtration_step, Mri_100.shift_step]

omit hg in
private theorem modular_transition_weight_bound (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_bounded_integral_filtration (((y.prime_weight_bound_of_uniform_estimate A).represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) (A + 1) := by
  have hA := Mri_100.bounded_filtration_truncate y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [Mri_100.rounded_filtration_step, Mri_100.shift_step]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem residual_bilinear_pairing_identity (y : M.F) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') =
    (SaturatedSiegelFamilyData.const (𝔟.matrix_action_value g c)).estimate_of_single_depth_weight g (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y) + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) c.z' := by
  rw [SaturatedSiegelFamilyData.residual_bilinear_identity hg]
  exact HomogeneousEliminationData.pairing_box_add_of_opposite c.adj_100.symm (homogeneous_elimination_of_adjoint_difference c y).symm (matrix_action_filtration_compatible 𝔟 g c).symm

private theorem scaled_action_pairing_estimate (y : M.F) (A : ℕ) :
    𝔟.estimate_of_single_depth_weight g (y.prime_weight_bound_of_uniform_estimate A) - 𝔟.estimate_of_single_depth_weight g c.z ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A) ⊞₂ c.z') := by
  have i₁ := (single_depth_transition hg 𝔟 (y.prime_weight_bound_of_uniform_estimate A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (single_depth_transition hg (SaturatedSiegelFamilyData.const (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) c.z'))) fun θ hθ => by
      rw [← modular_transition_one_zero, ← residual_bilinear_pairing_identity hg 𝔟 c]
      exact action_filtration_estimate hg 𝔟 c (modular_transition_weight_bound y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← SaturatedSiegelFamilyData.depth_weight_eq_interval_integral hg,
    ← SaturatedSiegelFamilyData.depth_weight_eq_interval_integral hg] at h
  rw [residual_bilinear_pairing_identity hg 𝔟 c]
  simpa using h

theorem transformed_action_estimate (y : M.F) :
    𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') := by
  set φ := 𝔟.matrix_action_value g c
  set k := √𝔟.exi_111 + isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top φ)
  have bound : ∀ A : ℕ, 𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top φ) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') ≤
      k * dist y (y.prime_weight_bound_of_uniform_estimate A) := fun A => by
    have h₁ := weight_sub_le_sqrt_rank_mul_dist hg 𝔟 y (y.prime_weight_bound_of_uniform_estimate A)
    have h₂ := scaled_action_pairing_estimate hg 𝔟 c y A
    rw [residual_bilinear_pairing_identity hg 𝔟 c, SaturatedSiegelFamilyData.residual_bilinear_identity hg] at h₂ ⊢
    have h₃ := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top φ) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y)
    have h₄ := c.siegel_value_le_of_polynomial_map.action_map_lipschitz.dist_le_mul (y.prime_weight_bound_of_uniform_estimate A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.prime_weight_bound_of_uniform_estimate A)] at h₄
    nlinarith [matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top φ)]
  have lim := (Mri_100.tendsto_dist_approx_zero y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
