module
public import P.ExistsUniformLocalConstant_M92711
public import P.FiniteFiberMapEqModification_M81457
public import P.DistNormalizeLeOfZero_M88122
public import P.SubmodulePreorder_M44948
public import P.TransformedUnitPow_M45835
public import P.UnitActionPreservesPrimeWeight_M53343
public import P.EqOfSquareCornerBounds_M47320
public import P.TendstoBilinearForm_M41737
public import P.IntegralityInvariantUnderModification_M41177
public import P.FrameDistSqEqIntegral_M53332
public import P.IndependentSumMatrixEstimate_M99878
public import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

private theorem dist_smul_automorphism {L : Type} [CompleteValuedLattice L] (e : lattice_automorphism_subgroup L) (a b : Mri_100 L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : Mri_100 L, dist u v ^ 2 = matrix_family_bilinear_form u u + matrix_family_bilinear_form v v - 2 * matrix_family_bilinear_form u v := by
    intro u v
    simp only [matrix_family_bilinear_form, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, lattice_automorphism_subgroup.bilinear_form_smul_invariant, lattice_automorphism_subgroup.bilinear_form_smul_invariant, lattice_automorphism_subgroup.bilinear_form_smul_invariant]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem padic_unit_family_estimate (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) (h_le_634 : N.up.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_1758 : N.exi_145.mul_volume_ball_le_lintegral_of_circle_average = 0)
    {y : M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hfp : signed_level_condition N p fun _ (_ : Unit) => y) (x : padic_matrix_set_transform p → M.F)
    (hx : ∀ s : (padic_matrix_set_transform p)ˣ, ExtendedRiemannHypothesis_1.PrimeReduction_3.filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ • y) (x s)) :
    ∃ ξ : scalar_extension_condition_1 p M, ξ.transcendental_parameter_condition ∧
      (∀ s : padic_matrix_set_transform p, s ≠ 0 → s ≠ 1 → ξ.exi_113 (s : OnePoint (padic_matrix_set_transform p)) = x s) ∧
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up ξ = -matrix_family_bilinear_form N.exi_145 y ∧
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 ξ = -matrix_family_bilinear_form N.up y ∧
      ξ.coefficient_bound_of_algebraic_independence ≤ -matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y := by
  classical
  haveI : CompleteSpace (scalar_extension_condition_1 p M) := Mri_100.exists_field_model_of_saturation
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, h_loc_8654⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have h_loc_13557 : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.prime_weight_bound_of_uniform_estimate n).step a = ⊤ := by
    intro n a ha
    rw [Mri_100.truncated_filtration_step, if_pos ha.le]
  have h_loc_15138 : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.prime_weight_bound_of_uniform_estimate n).step a = ⊥ := by
    intro n a ha
    rw [Mri_100.truncated_filtration_step, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have h_loc_13228 : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.local_approximation_bound p D (max c 0) (y.prime_weight_bound_of_uniform_estimate n) :=
    fun n D hD => LocalPrimeMeasure_2.local_approximation_truncate (h_loc_8654 D hD ()) _
  choose ξ hfin h_arg_4466 h_arg_6380 h_arg_11557 con_105 using fun n : ℕ =>
    LocalPrimeMeasure_2.bounded_steps_approximation measure_singleton_zero h_le_634 h_loc_1758 (h_loc_13557 n) (h_loc_15138 n) (h_loc_13228 n)
  have hlo_133 : ∀ (n : ℕ) (s : (padic_matrix_set_transform p)ˣ), (s : padic_matrix_set_transform p) ≠ 1 →
      (ξ n).exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = (x s).prime_weight_bound_of_uniform_estimate n := by
    intro n s hs
    obtain ⟨K, hK⟩ := h_arg_4466 n
    obtain ⟨c', hc'⟩ := hx s
    refine ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.eq_of_square_corner_bounds p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [LocalPrimeMeasure_2.unit_action_preserves_prime_weight] at h1
    have h2 := LocalPrimeMeasure_2.truncated_filtration_comparison (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have h_loc_3743 : ∀ (n : ℕ) (s : (padic_matrix_set_transform p)ˣ), dist ((x s).prime_weight_bound_of_uniform_estimate n) (x s) ≤ dist y (y.prime_weight_bound_of_uniform_estimate n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.prime_weight_bound_of_uniform_estimate n) +
        2 * (|c'| / (p : ℝ) ^ D * √(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)))) atTop (𝓝 (dist y (y.prime_weight_bound_of_uniform_estimate n))) := by
      have := (((ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.tendsto_div_qparam_pow p |c'|).mul_const
        (√(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)))).const_mul 2).const_add (dist y (y.prime_weight_bound_of_uniform_estimate n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := unit_action_hom (N.tor p D (ExtendedRiemannHypothesis_1.PrimeReduction_3.transform_padic_unit D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)) :=
      ExtendedRiemannHypothesis_1.PrimeReduction_3.prime_measure_square_corner_bounds.dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).prime_weight_bound_of_uniform_estimate n) ((g • y).prime_weight_bound_of_uniform_estimate n) ≤ dist (x s) (g • y) := by
      simpa using (Mri_100.lipschitz_scaled_projection (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).prime_weight_bound_of_uniform_estimate n = g • (y.prime_weight_bound_of_uniform_estimate n) := (LocalPrimeMeasure_2.unit_action_preserves_prime_weight _ _ _).symm
    have spe_100 : dist ((g • y).prime_weight_bound_of_uniform_estimate n) (g • y) = dist y (y.prime_weight_bound_of_uniform_estimate n) := by
      rw [e2, dist_smul_automorphism, dist_comm]
    have t := dist_triangle4 ((x s).prime_weight_bound_of_uniform_estimate n) ((g • y).prime_weight_bound_of_uniform_estimate n) (g • y) (x s)
    have finite_prime_condition_of_max_valuation_diff := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.prime_weight_bound_of_uniform_estimate n) with he
  have he0 : Tendsto e atTop (𝓝 0) := Mri_100.tendsto_dist_approx_zero y
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) :=
    Infinite.of_injective (fun a : padic_matrix_set_transform p => (a : OnePoint (padic_matrix_set_transform p))) OnePoint.coe_injective
  have h_loc_11972 : ∀ᶠ s : OnePoint (padic_matrix_set_transform p) in cofinite,
      ∃ u : (padic_matrix_set_transform p)ˣ, (u : padic_matrix_set_transform p) ≠ 1 ∧ s = ((u : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    have hfin : ({((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), OnePoint.infty} :
        Set (OnePoint (padic_matrix_set_transform p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra eva_108
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at eva_108
      obtain ⟨h0, h1, -⟩ := eva_108
      have h_loc_23187 : a ≠ 0 := fun h => h0 (by rw [h])
      have h_loc_21736 : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a h_loc_23187, h_loc_21736, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, isi_100 a ^ 2 + isi_100 b ^ 2 - 2 * matrix_family_bilinear_form a b = dist a b ^ 2 := by
      intro a b
      simp only [matrix_family_bilinear_form]
      ring
    have lim : Tendsto (fun s => isi_100 (ξ n) ^ 2 + isi_100 (ξ m) ^ 2 - 2 * matrix_family_bilinear_form ((ξ n).exi_113 s) ((ξ m).exi_113 s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((TranscendentalParameter.tendsto_specialized_pairing (ξ n) (ξ m)).const_mul 2).const_sub (isi_100 (ξ n) ^ 2 + isi_100 (ξ m) ^ 2)
      convert this using 2
      simp only [matrix_family_bilinear_form]
      ring
    have hb : ∀ᶠ s in cofinite,
        isi_100 (ξ n) ^ 2 + isi_100 (ξ m) ^ 2 - 2 * matrix_family_bilinear_form ((ξ n).exi_113 s) ((ξ m).exi_113 s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [h_loc_11972] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ n) ((u : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
        ← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ m) ((u : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), hlo_133 n u hu, hlo_133 m u hu, key]
      have t := dist_triangle ((x u).prime_weight_bound_of_uniform_estimate n) (x u) ((x u).prime_weight_bound_of_uniform_estimate m)
      have h1 := h_loc_3743 n u
      have h2 := h_loc_3743 m u
      have h3 := dist_comm (x (u : padic_matrix_set_transform p)) ((x u).prime_weight_bound_of_uniform_estimate m)
      have h4 : dist ((x u).prime_weight_bound_of_uniform_estimate n) ((x u).prime_weight_bound_of_uniform_estimate m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have smo_100 : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have h_loc_17199 : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨is_compatible_lie_extension, lie_103⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨is_compatible_lie_extension, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [lie_103 m hm, lie_103 n hn]
  obtain ⟨h_mem_2366, hlim⟩ := cauchySeq_tendsto_of_complete h_loc_17199
  have h_loc_9113 : Tendsto (fun n : ℕ => y.prime_weight_bound_of_uniform_estimate n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using Mri_100.tendsto_dist_approx_zero y)
  have h_loc_1427 : ∀ s : padic_matrix_set_transform p, s ≠ 0 → s ≠ 1 → h_mem_2366.exi_113 (s : OnePoint (padic_matrix_set_transform p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).exi_113 (s : OnePoint (padic_matrix_set_transform p))) atTop (𝓝 (h_mem_2366.exi_113 s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => TranscendentalParameter.controlled_differential_dist_le (ξ n) h_mem_2366 _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).exi_113 (s : OnePoint (padic_matrix_set_transform p))) atTop (𝓝 (x s)) := by
      have integral_polynomial_hypothesis_of_aux_conditions : ∀ n, (ξ n).exi_113 (s : OnePoint (padic_matrix_set_transform p)) = (x s).prime_weight_bound_of_uniform_estimate n :=
        fun n => hlo_133 n (Units.mk0 s h0) h1
      simp_rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using Mri_100.tendsto_dist_approx_zero (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up h_mem_2366 = -matrix_family_bilinear_form N.exi_145 y := by
    have h1 := PolynomialMeasures_2.tendsto_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) N.up (ξ n)) atTop
        (𝓝 (-matrix_family_bilinear_form N.exi_145 y)) := by
      simp_rw [h_arg_6380]
      exact (PolynomialMeasures_2.tendsto_bilinear_form_1 tendsto_const_nhds h_loc_9113).neg
    exact tendsto_nhds_unique h1 h2
  have h_mem_2316 : TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 h_mem_2366 = -matrix_family_bilinear_form N.up y := by
    have h1 := PolynomialMeasures_2.tendsto_single_depth_weight OnePoint.infty (tendsto_const_nhds (x := N.exi_145)) hlim
    have h2 : Tendsto (fun n => TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty N.exi_145 (ξ n)) atTop (𝓝 (-matrix_family_bilinear_form N.up y)) := by
      simp_rw [h_arg_11557]
      exact (PolynomialMeasures_2.tendsto_bilinear_form_1 tendsto_const_nhds h_loc_9113).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -matrix_family_bilinear_form N.up (y.prime_weight_bound_of_uniform_estimate n) - matrix_family_bilinear_form N.exi_145 (y.prime_weight_bound_of_uniform_estimate n)) atTop
      (𝓝 (-matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y)) :=
    (PolynomialMeasures_2.tendsto_bilinear_form_1 tendsto_const_nhds h_loc_9113).neg.sub
      (PolynomialMeasures_2.tendsto_bilinear_form_1 tendsto_const_nhds h_loc_9113)
  have hB : 0 ≤ -matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (con_105 n)
  have h_exists_127 : ∀ n, (ξ n).ideal_tuple_condition ≤ ENNReal.ofReal (-matrix_family_bilinear_form N.up (y.prime_weight_bound_of_uniform_estimate n) - matrix_family_bilinear_form N.exi_145 (y.prime_weight_bound_of_uniform_estimate n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (con_105 n)
  have hle : h_mem_2366.ideal_tuple_condition ≤ ENNReal.ofReal (-matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y) := by
    refine (TranscendentalParameter.ideal_tuple_le_liminf h_mem_2366 ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h_exists_127)
  have h_finite_55 : h_mem_2366.transcendental_parameter_condition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h_le_6656 : h_mem_2366.coefficient_bound_of_algebraic_independence ≤ -matrix_family_bilinear_form N.up y - matrix_family_bilinear_form N.exi_145 y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨h_mem_2366, h_finite_55, h_loc_1427, hc0, h_mem_2316, h_le_6656⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
