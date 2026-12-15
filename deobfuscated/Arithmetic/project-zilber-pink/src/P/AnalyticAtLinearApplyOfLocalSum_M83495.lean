import P.AdjointRelationOfLocalCoordinates_M37676

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.S.PrimeIdealEstimates
open Matrix Complex finite_scale_index finite_scale_index.L Set Topology
variable {n d : ℕ} {D : ApproximateRootTranslations n} {ξ ν μ μ₀ : complex_coordinate_condition n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem fderiv_chart_comp_symm (x : complex_coordinate_condition n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • ad_mul_vec_eq_neg_swap (L := D.L) x x
theorem valuation_specialization_of_integral_generator {M : transform_compatible n ℂ} (h : X * M = -X) : X * algebra_transform_2 M = X := by
  rw [algebra_transform_2, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem exists_unimodular_congr_lower_bound_of_diag (h : X * ad D.L ℂ μ = -X) (t : PeriodUniformization D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (fderiv_chart_comp_symm (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem mul_ad_eq_zero_of_weights (c : μ ∈ homogeneous_system_of_integral_extension D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← valuation_specialization_of_integral_generator h, Matrix.mul_assoc, differential_height_reduction (eventually_cubic_difference_relation c) e, Matrix.mul_zero]
theorem addition_formula_derivatives (c₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (c : μ ∈ homogeneous_system_of_integral_extension D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : PeriodUniformization D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := truncated_exp_automorphism_and_inverse (ad_cube_eq_zero_of_neg_weight (eventually_cubic_difference_relation c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap ξ μ₀, e, neg_neg, fderiv_chart_comp_symm, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← ad_add_3, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := mul_ad_eq_zero_of_weights c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [PeriodUniformization, s, add_mulVec, fderiv_chart_comp_symm, add_zero, ← q, ← m, ← a.exists_integral_commutator_expansion] at t
    have := mul_ad_eq_zero_of_weights c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.adjoint_matrix_eq b, a.adjoint_matrix_eq b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem factorial_mem_prime_of_log_norm_bound {P : transform_compatible n ℂ} {K : Submodule ℂ (complex_coordinate_condition n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (complex_coordinate_condition d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    matrix_ext_of_eval_eq fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), matrix_ext_of_eval_eq fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem ana_103 (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem sum_vanishes_iff_on_uniqueness_sets {M : transform_compatible n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem exists_valuation_adapted_coordinates (h : μ₀ ∈ homogeneous_system_of_integral_extension D) : ∃ g g' y₀, PrincipalPartBasis D y₀ ∧ SurjectiveParabolicLieEndomorphism D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ val_166 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = twisted_mul_iterate D y v s} = prime_quotient_substitution_relations D μ₀ := by
  obtain ⟨y, v, s, h, wed_100, hs, e⟩ := h
  obtain rfl : μ₀ = twisted_mul_iterate D y v s := e
  obtain ⟨a, b, c⟩ := quadratic_embedding_action (y := y) wed_100 hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-block_mem_lie_algebra_iff v) * e2 D (-s)) *ᵥ μ, (analytic_action_orthogonality h wed_100 hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, truncated_exp_eq_one_add_ad hs, ← translation_eq_exponential]
    exact analytic_mul_eq_zero_dichotomy h wed_100 hs hs (transform_mem_substitution_relations (real_matrix_condition_of_group_member h wed_100 hs wed_100) ((analytic_action_orthogonality h wed_100 hs).2 q))
  · rw [← mulVec_mulVec, truncated_exp_eq_one_add_ad ((G D ℂ 2).neg_mem hs), ← complexify_vector_neg, ← translation_eq_exponential]
    exact transform_mem_substitution_relations (real_matrix_condition_of_group_member h wed_100 hs ((G D ℝ 1).neg_mem wed_100)) (analytic_mul_eq_zero_dichotomy h wed_100 hs ((G D ℂ 2).neg_mem hs) q)

theorem uniform_submodule_bounds : intermediate_valuation_condition_2 := fun n D μ₀ h₀ => by
  have c₀ := eventually_cubic_difference_relation h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, h_arg_11504⟩ := exists_valuation_adapted_coordinates h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := exists_quartic_duplication_matrix n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * algebra_transform_2 (ad D.L ℂ μ₀) = -algebra_transform_2 (ad D.L ℂ μ₀) := by rw [algebra_transform_2, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : algebra_transform_2 (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -algebra_transform_2 (ad D.L ℂ μ₀) := by rw [algebra_transform_2, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have projection_eq_of_bracket_eq_zero : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → algebra_transform_2 (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, spe_100⟩ := factorial_mem_prime_of_log_norm_bound (P := algebra_transform_2 (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := mollify_support_and_fderiv D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => projection_eq_of_bracket_eq_zero v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have is_term_of_coordinate_selection : algebra_transform_2 (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, spe_100, Matrix.mul_one]
  have self_adjoint_lie_projection_reindex : Y * algebra_transform_2 (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, spe_100, Matrix.one_mul]
  have image_mem_of_dual_frames : ad D.L ℂ μ₀ * A = -A := by rw [← is_term_of_coordinate_selection, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have measure_normalization_constant : Y * ad D.L ℂ μ₀ = -Y := by rw [← self_adjoint_lie_projection_reindex, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have monodromy_sup : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, image_mem_of_dual_frames, neg_mulVec]
  have eval_product_coeff_relation := fun w => (truncated_exp_automorphism_and_inverse (ad_cube_eq_zero_of_neg_weight c₀ (monodromy_sup w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ prime_quotient_substitution_relations D μ₀ := fun w q => h_arg_11504.le ⟨_, cubic_threshold_le.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → PeriodUniformization D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (parameter_product_le_1 _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have eventually_residue_span_bound := fun w q X => addition_formula_derivatives (X := X) (d := mollify_support_and_fderiv D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (monodromy_sup w) (tr w q)
  have sj : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ cubic_threshold_le).trans h_arg_11504).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, projection_eq_of_bracket_eq_zero _ (by rw [e₀, ← a.exists_integral_commutator_expansion, (parameter_product_le_1 ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → IntegralDifferentialBasis D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (eval_product_coeff_relation w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (sum_vanishes_iff_on_uniqueness_sets (X := Y * e2 D (-(A *ᵥ w)))).2 ((eventually_residue_span_bound w q _).2 (by rw [k]; exact measure_normalization_constant)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, spe_100, rank_one, Fintype.card_fin] at this
  have paired_splitting_comparison : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → IntegralDifferentialBasis D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      IntegralDifferentialBasis D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (sum_vanishes_iff_on_uniqueness_sets (X := (of F)ᵀ)).1 f.2.1
    replace f' := (sum_vanishes_iff_on_uniqueness_sets (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (ad_cube_eq_zero_of_neg_weight c₀ (monodromy_sup w)).1
      simpa only [Matrix.mul_assoc, is_term_of_coordinate_selection, Matrix.zero_mul] using this
    have k := valuation_specialization_of_integral_generator ((eventually_residue_span_bound w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, eval_product_coeff_relation, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (exists_unimodular_congr_lower_bound_of_diag f (tr w q)).trans (exists_unimodular_congr_lower_bound_of_diag f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (ana_103 _).comp (ana_103 w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (parameter_product_le_1 _ q).2.1).mono fun w k => k ?_,
    def_101.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => paired_splitting_comparison w w' _ q q' (fr w q)
      ((congrArg (IntegralDifferentialBasis D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (ana_103 _).comp ((parameter_product_le_1 _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, matrix_criterion_of_valuation_reduction, ← e₀], image_mem_of_dual_frames, by rw [← transpose_mul, spe_100, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.exi_104 b).exists_integral_commutator_expansion, monodromy_sup, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [paired_splitting_comparison w w' F q q' f f']

end ArithmeticMatrix.S.PrimeIdealEstimates
