import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.ModularMeasure_3 MetricCone

namespace modular_approximation_step

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem valuation_matrix_add_smul {D : characteristic_locus → Γ} {T : characteristic_locus → Θ} {V : characteristic_locus → Δ} (h : Indep D T) (hV : observable_relation V T) {a : W.M.F}
    (ha : PrimeLocalAnalysis.bou_100 T a) (l : ℝ≥0) : l • witt_lift_matrix_condition W D ⊞₂ (a ⊞₂ l • witt_lift_matrix_condition W V) = a ⊞₂ l • witt_lift_matrix_condition W (exi_114 D V) := by
  have degree_expression_le_exp := (mem_polar_cone_of_local (W := W) h.1).smul l
  have specialize_bivariate_coeffs_2 : PrimeLocalAnalysis.bou_100 D (l • witt_lift_matrix_condition W D) := bounded_and_zero_smul (bounded_parameter_set_of_loc h.1) l
  have definable_iterate_growth_bounds : PrimeLocalAnalysis.bou_100 T (l • witt_lift_matrix_condition W V) := (bounded_and_zero_smul (bounded_parameter_set_of_loc (h.2.1.smooth_curve_pair_function hV)) l).mono hV
  rw [(independent_sum_and_orthogonality (indep_of_observable_relation h hV)).1, smul_metric_cone_box, binary_sum_comm a, (indep_dist_and_assoc h degree_expression_le_exp specialize_bivariate_coeffs_2 definable_iterate_growth_bounds ha).2]
  exact binary_sum_comm _ _

omit [NeZero Q] in
theorem trace_bound_of_independence {j : ℕ} {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : ReductionCompatible W j}
    (hY : reduction_scale_condition Z x a l Y) (ha : PrimeLocalAnalysis.bou_100 Z a) {D E : characteristic_locus → ZMod (p ^ j)} (hu : siegel_uniformization_1 (exi_114 D E))
    (hi : Indep (exi_114 D E) Z) :
    l • witt_lift_matrix_condition W D ⊞₂ Y E = filtration_level_condition_bounded_filtration_map (exi_114 D E) (a ⊞₂ l • witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)))) := by
  obtain ⟨-, successor_subspace, h_loc_474⟩ := uniform_pair_iff.1 hu
  have finite_configuration_data : Indep D (exi_114 Z E) := indep_of_observable_relation (indep_coordinate_complement h_loc_474 hi) (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have definable_iterate_growth_bounds : observable_relation (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exi_114 Z E) := by analytic_polynomial_condition_holds_2
  have transform_polynomial_pair : PrimeLocalAnalysis.bou_100 (exi_114 Z E) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E))) :=
    exists_uniform_witt_bound_1 (ha.mono (observable_relation_prime_power_zero_one _ _)) (bounded_and_zero_smul (bounded_parameter_set_of_loc ((finite_configuration_data.2.1).smooth_curve_pair_function definable_iterate_growth_bounds)) l |>.mono definable_iterate_growth_bounds)
  rw [hY.2 E successor_subspace (indep_of_observable_left hi (coordinate_pair_relation _ _)), scaled_integer_observable, filtration_map_eq_of_mutual_observability (by analytic_polynomial_condition_holds_2) (observable_residual_right E),
    ← filtration_map_independent_sum finite_configuration_data (coordinate_pair_relation _ _) ((mem_polar_cone_of_local (W := W) finite_configuration_data.1).smul l) (bounded_and_zero_smul (bounded_parameter_set_of_loc finite_configuration_data.1) l) transform_polynomial_pair,
    valuation_matrix_add_smul finite_configuration_data definable_iterate_growth_bounds (ha.mono (observable_relation_prime_power_zero_one _ _))]

theorem entropy_error_le_one {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.exists_uniform_residue_bound
  have blo_104 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_lt_532 : 0 < J⁻¹ ^ 3 := by positivity
  have h_le_5033 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) blo_104
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_lt_532.le, by linarith⟩ ⟨by linarith, h_le_5033⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.exists_uniform_approximation_exponent
  have analytic_at_of_local_condition : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root analytic_at_of_local_condition]⟩

end modular_approximation_step

open modular_approximation_step in
theorem modular_approximation_step_1 : modular_approximation_step := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, successor_subspace, h_loc_17204⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, finite_configuration_data⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) (successor_subspace.1.exi_114 hs.loc)
  have h_loc_474 : Indep D E := indep_of_observable_relation finite_configuration_data (observable_relation_prime_power_zero_one _ _)
  have h_loc_19458 : Indep (exi_114 D E) Z := (indep_pair_rotate finite_configuration_data h_loc_17204).symm
  set E' : characteristic_locus → ZMod (p ^ j) := fun ω => E ω + D ω with hle_121
  have h_loc_19428 : observable_relation E' (exi_114 D E) := by rw [hle_121]; analytic_polynomial_condition_holds_2
  obtain ⟨h_loc_3626, h_arg_11695⟩ := shift successor_subspace h_loc_474.symm (random_variable_relation_refl D)
  have part : observable_relation (exi_114 D E) (exi_114 D E') := fun ω ω' e => by
    simp only [exi_114, Prod.mk.injEq, hle_121] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_loc_10175 : Indep (exi_114 D E') Z := indep_of_observable_left h_loc_19458 (observable_relation_pair_1 (observable_relation_prime_power_zero_one _ _) h_loc_19428)
  refine equivariant_bound_of_indep hY.1 (frame_smul_equiv valuation_assignment_equivariant l) (uniformization_of_pair_transform successor_subspace uD h_loc_474.symm) ?_
  rw [binary_sum_comm (Y _), binary_sum_comm (Y E), trace_bound_of_independence hY hs.fix (uniformization_of_pair_transform uD h_loc_3626 h_arg_11695.symm) h_loc_10175,
    trace_bound_of_independence hY hs.fix (uniformization_of_pair_transform uD successor_subspace h_loc_474) h_loc_19458, filtration_map_eq_of_mutual_observability (observable_relation_pair_1 (observable_relation_prime_power_zero_one _ _) h_loc_19428) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (exi_114 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (exi_114 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, exi_114]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, exi_114]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨coordinate_valuation_data, coordinate_variable⟩, ga⟩ := hP (exi_114 D E) S h_loc_19458 size
  have fueter_polya_count : prime_power_lift_condition_reindex g D = D := reindex_eq_of_observable coordinate_valuation_data (observable_relation_prime_power_zero_one _ _)
  have h_loc_12546 : prime_power_lift_condition_reindex g E' = E' := reindex_eq_of_observable coordinate_valuation_data h_loc_19428
  set V := exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')) with hV
  have definable_iterate_growth_bounds : observable_relation V (exi_114 Z (exi_114 D E)) := by rw [hV, hle_121]; analytic_polynomial_condition_holds_2
  have h_loc_5738 : Loc V := (hs.loc.exi_114 h_loc_19458.1).smooth_curve_pair_function definable_iterate_growth_bounds
  rw [← bounded_filtration_map_mem (exi_114 D E) _ g coordinate_valuation_data, smul_bounded_filtration_map, coordinate_valuation_data]
  refine (dist_filtration_map_le_1 _ _ _).trans ?_
  have h_loc_19474 : prime_power_lift_condition_reindex g V = exi_114 D (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound E')) := by
    show exi_114 (prime_power_lift_condition_reindex g D) (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g E'))) = _
    rw [fueter_polya_count, h_loc_12546]
  rw [smul_box_add, smul_comm, smul_local_observable g h_loc_5738, h_loc_19474]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (exi_114 D E) := indep_of_observable_left h_loc_19458.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E') hs.eventually_norm_sub_fderiv_le_second_variable iX (by rw [hle_121]; analytic_polynomial_condition_holds_2)
  obtain ⟨finite_index_system_data, i₂⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E) hs.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨u₃, i₃⟩ := uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound D) finite_index_system_data i₂ (by analytic_polynomial_condition_holds_2)
  have h_loc_9419 : siegel_uniformization_1 V := uniformization_of_pair_transform uD u₁ (indep_of_observable_relation i₁ (observable_relation_prime_power_zero_one _ _)).symm
  have h_loc_2884 := h_loc_9419.prime_power_lift_condition_reindex g
  rw [h_loc_19474] at h_loc_2884
  have h_loc_10316 := uniformization_of_pair_transform uD u₃ (indep_of_observable_relation i₃ (observable_relation_prime_power_zero_one _ _)).symm
  have sta_101 : witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E))) = witt_lift_matrix_condition W (exi_114 D (valuation_of_directional_difference (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exists_uniform_adjoint_residual_bound D))) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [exi_114, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : thi_100 (fun ω => exi_114 D (valuation_of_directional_difference (prime_power_lift_condition_reindex g (x ∘ Z)) (exists_uniform_adjoint_residual_bound E')) ω ≠ exi_114 D (valuation_of_directional_difference (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E)) (exists_uniform_adjoint_residual_bound D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (event_functional_mono fun ω eva_108 => ?_).trans coordinate_variable
    intro heq
    apply eva_108
    simp only [exi_114, valuation_of_directional_difference, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [valuation_of_directional_difference, hS, exists_uniform_adjoint_residual_bound, hle_121, exi_114, Function.comp]
    push_cast
    ring
  obtain ⟨mat_110, submodule_dimension_bound_of_span⟩ := entropy_error_le_one hN hj hs.size.2.2
  have mab_100 := estimate_of_small_disagreement (frame_smul_equiv (valuation_assignment_equivariant (W := W)) l) (valuation_le_iff_inv_mul_mem_comap.1 ((valuation_matrix_le_self (W := W)).smul l)) h_loc_2884 h_loc_10316 hpr mat_110
  rw [sta_101]
  linarith

end w_arith.E.PrimePowerResidues
