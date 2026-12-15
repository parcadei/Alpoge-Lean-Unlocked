import P.ExistsBranchedFibersAndPullback_M52592
import P.LieNormBound_M15518
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.NormalizerReductionOfContinuity_M06093

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixSubspaces
open Matrix Finset Complex finite_scale_index.L finite_scale_index.LT finite_scale_index.indexed_polynomial_row.R IntegralMatrix NumberFieldPrimes finite_scale_index.E.ArithmeticCoordinates_2
open polynomial_differentiation_condition_1 (com_124)
open indexed_polynomial_row (map_aeval_eq_zero_of_ker_le scaled_matrix_product_expansion linearized_chart_valuation_condition hypersurface_size_condition_1)
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {a : complex_coordinate_condition D.n ℚ}
theorem ad_vanishes_on_chart (h : a ∈ D.exists_common_valuation_denominator U) : ∀ b ∈ map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b = 0 :=
  (chart_bound_le_of_column_choice (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← chain_matrix_conditions_iff_descends.1 m, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 h b u, neg_zero, mulVec_zero]
theorem eq_zero_of_mem_complexify_bot {n : ℕ} {x : complex_coordinate_condition n ℂ} (h : x ∈ exists_uniform_bound_of_small_sq_integral ⊥) : x = 0 := (linear_map_mem_of_span (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem valuation_condition_of_scaled_matrix {n N : ℕ} {A : transform_compatible n ℤ} {α : transform_compatible n ℚ} (h : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = (N : ℚ) • α) : inv_smul_labelled_row_array N (com_124 α) := fun i j => by
  rw [show ((N : ℂ) • com_124 α) i j = (A i j : ℂ) by simpa [com_124, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem eq_zero_of_pairing_zero (ty : linearized_chart_valuation_condition) (el : hypersurface_size_condition_1) (pl : kernel_generator_valuation_condition_1) : sized_field_descent_condition := by
  intro D
  have count_le_succ_height_mul_pi := lie_trace_nondegeneracy_of_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2
  have lie_normalizer_reduction_1 := normalizer_reduction_of_continuity lie_norm_bound lie_matrix_norm_bound count_le_succ_height_mul_pi (polynomial_continuity_of_lie_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (scaled_mul_mem_filtration D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr definable_coordinate_bounds => ?_⟩
  have h_mem_1071 := gp.eventually_common_zero_condition.1.1
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h_mem_1071
  have h := matrix_condition_iff_auxiliary.1 fa
  obtain ⟨⟨t1, t2⟩, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := gp.block_perturbation_estimate
  have tt : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ scaled_matrix_product_expansion D U t := ⟨t1, ad_mul_vec_self_1 _⟩
  have tV : ∀ a ∈ scaled_matrix_product_expansion D U t, ∀ b ∈ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (ad_vanishes_on_chart m.1) fun b k => integral_base_of_positive_level a m b k.2
  have h_ne_212 : ∀ a ∈ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t, ∀ b ∈ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [ad_add_3, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, evr_100, b', blm_100, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, ad_mul_vec_eq_neg_swap a b', ad_vanishes_on_chart blm_100.1 a a1, neg_zero, add_zero]
    exact (lie_compatible_chart h_mem_1071.1).2.1 a a1 b evr_100
  have h_le_5287 : scaled_matrix_product_expansion D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ mem_matrix_centralizer_iff.2 fun b k => by rw [ad_mul_vec_eq_neg_swap, tV a m b (tr.sub.2 k), neg_zero]
  have IrreducibleChartCriterion : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := t2 _ t1 (ad_mul_vec_self_1 _)
  have exists_uniform_fixed_space_bounds := fun e fa => (ty D U y gp.eventually_common_zero_condition.1).2 e (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) x 𝔱 fa ⟨h_mem_1071.1.1, fun a m b k => Submodule.mem_sup_left (h_ne_212 a m b k), by
    obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U y h_mem_1071.1).2.2.1
    rw [derivation_residue_sup, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (derivation_residue_set_le_iff.2 le_linearized_chart a1) (derivation_residue_inf.ge ⟨a2, mem_real_span_of_rational_duals.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, ad_sub_1, sub_mulVec, IrreducibleChartCriterion, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => h_ne_212 a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, derivation_residue_set_le_iff.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨mul_pow_add_sq_le, ε, σ, μ, ν, h_loc_22067, h_loc_16105, h_arg_8412, h_arg_6435, hμ, sl, denominator_ne_zero_and_spec, h_loc_23940, h_le_8749, mollify_support_and_fderiv, kind⟩ := exists_uniform_fixed_space_bounds e fa
  have h_loc_6817 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), exists_integral_commutator_expansion D.L a b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) :=
    commutator_mem_of_ad_mem fun a m b k => h_ne_212 a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have complex_linear_combination_1 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t), ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), exists_integral_commutator_expansion D.L a b = 0 := fun a m b k =>
    eq_zero_of_mem_complexify_bot (commutator_mem_of_ad_mem (V := scaled_matrix_product_expansion D U t) (W' := ⊥) (fun a m => ad_vanishes_on_chart m.1) a m b k)
  have h_loc_9573 : ∀ P : Submodule ℂ (transform_compatible D.n ℂ), (∀ ω ∈ W.matrix_sequence_congruence D, com_124 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) h_arg_8412
  have h_mem_216 : ε ∈ exists_common_valuation_denominator D.L ℂ := fun a => h_loc_9573 (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (linear_map_mem_of_span (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (com_124 ω) ∘ₗ matrix_to_derivation_polynomial D.L ℂ) (LinearMap.mulRight ℂ (com_124 ω) ∘ₗ matrix_to_derivation_polynomial D.L ℂ))).2
      (fun b _ => by
        change com_124 ω * ad D.L ℂ (rational_to_complex_linear _ b) = ad D.L ℂ (rational_to_complex_linear _ b) * com_124 ω
        rw [ad_complexification_1]; exact (of_real_matrix_mul_1 _ _).symm.trans ((congrArg com_124 (m b)).trans (of_real_matrix_mul_1 _ _))) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  have h_le_2882 : ∀ a b, exists_integral_commutator_expansion D.L a (ε *ᵥ b) = ε *ᵥ exists_integral_commutator_expansion D.L a b := fun a b => by rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, h_mem_216]
  have h_loc_8015 : ∀ V : RootCorootAxioms D.n, (∀ ω ∈ W.matrix_sequence_congruence D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ exists_uniform_bound_of_small_sq_integral V, ε *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral V := fun V k a m =>
    h_loc_9573 ((exists_uniform_bound_of_small_sq_integral V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => mul_vec_mem_of_span (fun b u => complexify_quadratic_matrix_mul_vec ω b ▸ ex_mem_closed_unit_ball (k ω o b u)) a m
  have h_mem_462 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ε *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := fun a m => mem_of_commutator_vanishes R fun b k => by rw [h_le_2882, exists_integral_commutator_expansion, (R.isolate_weight_component b k).1 a m, mulVec_zero]
  have h_loc_22149 := h_loc_8015 _ fun ω o => mul_vec_mem_linearized_chart (U := U) (chain_matrix_conditions_iff_descends.2 o)
  have specialize_integer_variables := exists_idempotent_of_prime_components R h.id fun a m => h.commute_local_parameter_pow s (h_loc_6817 a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (mem_of_commutator_vanishes R fun a m => by rw [← h.commute_local_parameter_pow s (h_loc_6817 a m), exists_integral_commutator_expansion, (R.isolate_weight_component a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := dependent_pair_germ_bound R j b
      rw [← k, mulVec_smul, (specialize_integer_variables j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.eq_zero_of_fixed_commutator_vanishes s a1 fun b m => (R.isolate_weight_component _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have lie_generators_eq_smul : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.proj_comp_smul_add i).1 (by
    rw [← hi, theta_data_image, mulVec_mulVec, h.ske_100 s (h.map τ fun τ _ => galois_comp_mem_root_set τ) (Ne.symm d), zero_mulVec, ← theta_data_image, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have h_mem_1859 : μ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := hμ ▸ h_mem_462 _ (galois_comp_mem_root_set σ (Submodule.smul_mem _ _ (block_mem_of_residue tr.tor.1.2.2)))
  have h_loc_3532 : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, h_loc_22067]
  refine ⟨⟨fun a m => homogeneous_relation_matrix fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.commute_local_parameter_pow s (h_loc_6817 a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) mul_pow_add_sq_le⟩, fun a b => have := definable_coordinate_bounds.pt.2.2.1; AnalyticFieldExtensions_3.mem_subfield_of_fixed_by_aut fun τ integral_projection_criterion => congrFun₂ (lie_generators_eq_smul τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => integral_projection_criterion _ ((definable_coordinate_bounds.pr i).2.2.2.1 j)])) a b, lie_generators_eq_smul starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : exists_integral_commutator_expansion D.L (R.z i) (R.z j) ∈ exists_uniform_bound_of_small_sq_integral 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.isolate_weight_component a k).1 _ m
      rw [exists_integral_commutator_expansion, exists_section_derivative_matrix, ((R.isolate_weight_component a k).2 i).1, ((R.isolate_weight_component a k).2 j).1, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.isolate_weight_component a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, h_loc_16105]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.isolate_weight_component a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.isolate_weight_component a k).2 j).1⟩) (coordinate_not_mem R i) rfl m
  · obtain ⟨r, k⟩ := dependent_pair_germ_bound R (R.polynomial_family_relation_of_det_bound i) (starRingAut ∘ R.z i)
    rw [← (definable_coordinate_bounds.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (theta_data_image starRingAut _ _).symm, (R.proj_comp_smul_add i).2.1] at k
    rw [← k, mulVec_smul, (specialize_integer_variables _).resolve_right fun o => (R.proj_comp_smul_add i).1 ?_]
    have := h.arithmeticAction_1 s (h_loc_6817 _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.commute_local_parameter_pow s (s.sub _ (hi ▸ h.le _)) _, o, exists_integral_commutator_expansion, exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_zero, ad_zero_2, zero_mulVec,
      ((R.isolate_weight_component _ (R.co i).1).2 i).1, exists_adjoin_generator_smul_sq] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ inv_smul_labelled_row_array q' w.1 ∧ inv_smul_labelled_row_array q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ smooth_mollifier_commutator_deriv_bound {e} → (∀ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t), k ∈ projection_sum_smul_eq_self a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ exists_integral_commutator_expansion D.L v b = exists_integral_commutator_expansion D.L v b by
    obtain ⟨w, q', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, h_le_4510, h_loc_24500⟩ := this
    refine ⟨w, q', a1, ⟨h_loc_22067, h_loc_16105, h_mem_216, fun ω m => ?_⟩, ⟨h_mem_1859, h_loc_3532, integral_realization_of_ad_cube ?_, fun z => ?_, a2, h_le_5287⟩, a3,
      homogeneous_relation_matrix fun j => (mulVec_mulVec _ _ _).symm.trans (le_one_sub_inv_mul _ (h.eval_product_coeff_relation _)), fun a m => ⟨iterate_two_pow_le_ack a m, ?_⟩, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, fun k g =>
        ⟨fun p p' => mem_centralizer_iff_forall_mul_comm.2 fun _ m => m ▸ h_le_4510 k g p p', fun a a0 complex_linear_part_basis p => mem_centralizer_iff_forall_mul_comm.2 fun _ m => m ▸ homogeneous_relation_matrix fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((h_arg_6435 ω m).imp fun _ => Eq.symm)) (mem_span_complexified_matrices m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • block_mem_lie_algebra_iff x)) = σ.mapMatrix (-I • ad D.L ℂ (block_mem_lie_algebra_iff x)) := by
        rw [← ad_smul_of_comm_ring]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, adjoint_matrix_mul_vec h_mem_216, Commute.mul_pow (h_mem_216 _), this, ← map_pow, smul_pow, ad_cube_eq_neg (mem_homogeneous_system_1 tr.tor.1.1), pow_three ε, h_loc_22067, h_loc_22067,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt mollify_support_and_fderiv).ne')
      have := (h.arithmeticAction_1 s (h_loc_6817 μ h_mem_1859) (h.eval_product_coeff_relation v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, exists_integral_commutator_expansion, ad_zero_2, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← iterate_two_pow_le_ack a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have valuation_specialization_of_integral_generator : ∀ k ∈ G D.L ℂ, k ∈ smooth_mollifier_commutator_deriv_bound {w.1} ⊓ projection_sum_smul_eq_self a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      completion_limit_of_lie_relations h s g a0 complex_linear_part_basis p.2.1 fun x => h_loc_24500 _ (by rw [mulVec_mulVec, mem_centralizer_iff_forall_mul_comm.1 p.1 _ rfl, ← mulVec_mulVec, le_one_sub_inv_mul _ (h.eval_product_coeff_relation _)]) (by
        rw [mulVec_mulVec, mem_centralizer_iff_forall_mul_comm.1 g.2 _ h_mem_216, ← mulVec_mulVec, mulVec_mulVec x, h_loc_16105])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← valuation_specialization_of_integral_generator k g p, h.uniform_bound_self_adjoint_integral_matrix, h.uniform_bound_self_adjoint_integral_matrix, symplectic_similitude_product_transport g, symplectic_similitude_product_transport g, h.uniform_bound_self_adjoint_integral_matrix, valuation_specialization_of_integral_generator _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, differential_comparison⟩
  · obtain ⟨c', h_arg_485⟩ := integral_submodule_of_field_condition R denominator_ne_zero_and_spec h_le_8749
    obtain ⟨g, hg⟩ := tor pl definable_coordinate_bounds dvd_rfl definable_coordinate_bounds.pt.2.1 denominator_ne_zero_and_spec h_arg_485
    obtain ⟨co, f1, ⟨w, g1, e1, h_loc_19995⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at h_loc_19995
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← h_loc_19995]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have h_loc_11468 : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, exists_integral_commutator_expansion D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.eval_product_coeff_relation u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (fixed_or_fixed_iff_ad_eigenvalue.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (h_le_8749.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have mem_valuation_subring_of_monic : ∀ f : complex_coordinate_condition D.n ℂ →+ complex_coordinate_condition D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (exists_integral_commutator_expansion D.L a b) = exists_integral_commutator_expansion D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (h_loc_11468 b).1 m
      exact (h_loc_11468 _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have uniform_bound_self_adjoint_integral_matrix : ∀ a b, killing_pairing_ne_zero D.L (w.1 *ᵥ a) b = killing_pairing_ne_zero D.L a (w.1 *ᵥ b) := fun a b => h_loc_19995 ▸ symplectic_similitude_product_transport g1 a b
    have h_loc_8457 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      mem_valuation_subring_of_monic (σ.toAddMonoidHom.compLeft _) (forall_of_comp_automorphism σ fun a => ⟨a, rfl⟩) (fun a => (theta_data_image σ e a).trans (by rw [m]; rfl)) fun a b =>
        (theta_data_image σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have exists_integral_regular_representation : ∀ k ∈ G D.L ℂ, k ∈ smooth_mollifier_commutator_deriv_bound {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      mem_valuation_subring_of_monic k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← mem_centralizer_iff_forall_mul_comm.1 p e rfl, ← mulVec_mulVec]; rfl)) (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (show SurjectiveParabolicLieEndomorphism D.L k.1 from g.1.1))
    have mixed_monomial_reconstruction : inv_smul_labelled_row_array q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((definable_coordinate_bounds.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.eval_product_coeff_relation μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (h_loc_11468 b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, definable_coordinate_bounds.pt.2.1, mixed_monomial_reconstruction, h_loc_19995.symm ▸ mixed_monomial_reconstruction, fun σ m =>
        homogeneous_relation_matrix fun j => forall_of_comp_automorphism σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (theta_data_image σ _ a).symm.trans (killing_pairing_intertwining s ww uniform_bound_self_adjoint_integral_matrix
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (h_loc_8457 σ m) (h_loc_8457 σ.symm ?_) a).symm) _,
      fun k g p _ => homogeneous_relation_matrix fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact killing_pairing_intertwining s ww uniform_bound_self_adjoint_integral_matrix (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (symplectic_similitude_product_transport g a b).trans) (exists_integral_regular_representation k g p)
          (exists_integral_regular_representation _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := killing_pairing_map_aut (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (h_loc_11468 v).1 m
      rw [exists_integral_commutator_expansion, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.eval_eq_zero_of_mapped_theta_vanishing u (p ▸ h.le u) b k
  have one : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, adjoint_translation_formula⟩ := s.exists_approx_of_decomposition_invariant
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (adjoint_translation_formula _ (h_loc_22149 a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.exists_common_valuation_denominator s (chain_matrix_conditions_iff_descends.2 h_mem_216) h_loc_22149
    have add_le_mul_add_div : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, h_loc_22067, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ exists_uniform_bound_of_small_sq_integral 𝔱) (LinearMap.range e'.mulVecLin ⊓ exists_uniform_bound_of_small_sq_integral 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ exists_uniform_bound_of_small_sq_integral 𝔱 ≤ (exists_uniform_bound_of_small_sq_integral 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ exists_uniform_bound_of_small_sq_integral 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ exists_uniform_bound_of_small_sq_integral 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.eval_product_coeff_relation, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.ske_100 s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e h_loc_16105) (le e' add_le_mul_add_div))
    have := (exists_uniform_fixed_space_bounds e' (matrix_condition_iff_auxiliary.2 h')).1
    omega
  have exists_kernel_vector_detecting_rows : ∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → exists_integral_commutator_expansion D.L a b = 0) → a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((linear_map_mem_of_span (S := exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ⊔ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (rational_to_complex_linear _) u v ▸ Submodule.add_mem_sup (ex_mem_closed_unit_ball u1) (ex_mem_closed_unit_ball v1)) m)
    have v2 := h_loc_8015 (scaled_matrix_product_expansion D U t) (fun ω o a m => ⟨mem_matrix_centralizer_iff.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, mem_matrix_centralizer_iff.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.eq_zero_of_fixed_commutator_vanishes s (one u u1) fun b o => by
      have := k b o
      rw [exists_integral_commutator_expansion, ad_add_3, add_mulVec, show _ *ᵥ b = 0 from complex_linear_combination_1 _ v2 b (o ▸ h.le b), add_zero] at this
      rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨is_compatible_lie_extension, d0, A, A', hA, hA'⟩, eval_tensor_polynomial, group_action_of_lie_data⟩ := (el y h_mem_1071.1.1 t (K * B ^ 2) IrreducibleChartCriterion).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (matrix_submodule_bound_combined i) (matrix_submodule_bound_combined j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have exists_uniform_adjoint_residual_bound : com_124 α * com_124 α⁻¹ = 1 := by rw [← of_real_matrix_mul_1, mul_nonsing_inv _ d0.isUnit, theta_lattice_compatibility]
  have hh : SurjectiveParabolicLieEndomorphism D.L (com_124 α) := fun a => (linear_map_mem_of_span (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (com_124 α) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
    (LinearMap.mulRight ℂ (com_124 α) ∘ₗ matrix_to_derivation_polynomial D.L ℂ ∘ₗ (com_124 α).mulVecLin))).2 (fun b _ => by
      change com_124 α * ad D.L ℂ (rational_to_complex_linear _ b) = ad D.L ℂ (com_124 α *ᵥ rational_to_complex_linear _ b) * com_124 α
      rw [complexify_quadratic_matrix_mul_vec, ad_complexification_1, ad_complexification_1]; exact (of_real_matrix_mul_1 _ _).symm.trans ((congrArg com_124 (hm.1 b)).trans (of_real_matrix_mul_1 _ _))) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) * k → k * com_124 α = com_124 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [ad_complexification_1] at p) eval_tensor_polynomial k rfl
  have m1 : com_124 (α - 1) = com_124 α - 1 := theta_lattice_compatibility ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, exists_integral_commutator_expansion D.L (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) b = 0 → com_124 α *ᵥ b = b := fun b p => by
    have := mem_span_of_kernel (B := α - 1) (fun b o => by rw [sub_mulVec, (group_action_of_lie_data b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (ad_complexification_1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, exists_uniform_adjoint_residual_bound, mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound⟩, N, hN.trans ((ArithmeticRepresentations.pow_le_span_bounded_monomials (ArithmeticRepresentations.add_le_pow_add_succ_1 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (ArithmeticRepresentations.truncated_cubic_coefficient_le (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), exists_kernel_vector_detecting_rows _ (sub_mem h_mem_1859 (mem_of_commutator_vanishes R fun a m => by
        rw [← h.commute_local_parameter_pow s (h_loc_6817 a m), exists_integral_commutator_expansion, (R.isolate_weight_component a m).1 μ h_mem_1859, mulVec_zero])) (by rw [mulVec_sub, h_loc_3532, mulVec_mulVec, h_loc_16105]) fun b p => by
      rw [exists_integral_commutator_expansion, ad_sub_1, sub_mulVec]; exact sub_eq_zero.2 (h.arithmeticAction_1 s (h_loc_6817 μ h_mem_1859) p), ⟨⟨hh, hh.exi_104 exists_uniform_adjoint_residual_bound⟩, mem_centralizer_iff_forall_mul_comm.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (complex_linear_combination_1 _ (ex_mem_closed_unit_ball tt) b (p ▸ h.le b)), fun a m => f1 a ((R.isolate_weight_component _ (ex_mem_closed_unit_ball (h_le_5287 tt))).1 a m), is_compatible_lie_extension, valuation_condition_of_scaled_matrix hA, valuation_condition_of_scaled_matrix hA',
    fun σ _ => complexify_fixed_by_automorphism σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (ex_mem_closed_unit_ball tt)).1
      rw [show SurjectiveParabolicLieEndomorphism D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have h_loc_5835 := exists_kernel_vector_detecting_rows ν denominator_ne_zero_and_spec h_loc_23940 fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, h_le_2882, show exists_integral_commutator_expansion D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((commutator_mem_scalar_extension (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (ad_complexification_1 a)).trans (mem_span_of_kernel (A := α - 1) (fun b o => integral_base_of_positive_level a m b ((group_action_of_lie_data b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν h_loc_5835).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.exists_spanning_field_generators s (fun z o => by rw [← r, exists_integral_commutator_expansion, ad_add_3, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (h_loc_6817 _ (h_mem_462 a m) z o)) k

end finite_scale_index.finitary_prime_condition.MatrixSubspaces
