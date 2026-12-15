import P.DefinableFormulaBlockMatrixData_M25579
import P.FieldRangeLeOfRatiosGenerate_M72342
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.LieNormBound_M15518

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {M : ℕ} {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} {y : complex_coordinate_condition D.n ℝ} {κ I : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → complex_coordinate_condition D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem projective_ratio_map {x : complex_coordinate_condition D.n ℝ} (h : HomogeneousEliminationData (θ x) (θ y)) : exists_intermediate_field_with_indep_generators θ c₀ y = exists_intermediate_field_with_indep_generators θ c₀ x := funext (ratio_eq_of_homogeneous_elimination_1 h c₀)
theorem tendsto_arithmetic_action {l : Filter I} (g : γ ∈ D.norm_kronecker_eq_mul M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => arithmeticAction_1 γ (z i)) l (𝓝[D.X] arithmeticAction_1 γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (arithmeticAction_1 γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => rescaled_vector_mem g).comp t
theorem mem_congruence_image_iff {N : ℕ} {β : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul N) (b : β ∈ D.norm_kronecker_eq_mul N) : γ * β⁻¹ ∈ D.norm_kronecker_eq_mul M ↔ ConjugatePeriodLattice M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => determinant_fiber_bound_1 (mul_mem g (inv_mem b)) ?_⟩
  · have := conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul h) (conjugate_period_lattice_refl (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := conjugate_period_lattice_mul h (conjugate_period_lattice_refl (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem exists_multiple_of_eigenvalue_mem (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → matrix_transformation_group D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.norm_kronecker_eq_mul 3) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.norm_kronecker_eq_mul M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (mem_congruence_image_iff a c.1).2 (local_conjugacy_of_period_lattice.2 (b.trans c.2.symm))⟩
variable (c : HomogeneousConePresentation D) (h : D.Base M θ 𝒯)
include c h
theorem continuous_at_gram_of_coordinates : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((analytic_on_complex_ball.P.pull_differentiable_germ_iff c).1 (h.integral_of_derivation_valuation_bounds k).1).continuousOn.comp c.ana_103.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem hypersurface_function_comparison {l : Filter I} [l.NeBot] {x : I → complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ HomogeneousEliminationData (θ (x i)) (θ (z i))) (r : Tendsto (fun i => exists_intermediate_field_with_indep_generators θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ y = u := by
  have t1 := (continuous_at_gram_of_coordinates c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((right_coordinate_ne_zero a.2 c₀).2 a.1)).symm.trans (congrArg _ (ratio_eq_of_homogeneous_elimination_1 a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem exists_matrix_family_of_nonzero_product (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => exists_intermediate_field_with_indep_generators θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.norm_kronecker_eq_mul M) ∧
      Tendsto (fun i => arithmeticAction_1 (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, local_orbit_comparison, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => holds_after_finite_extension.cone_extension_bound (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, evr_100⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.norm_kronecker_eq_mul M ∧ arithmeticAction_1 γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := local_orbit_comparison _ a.1
    have p : HomogeneousEliminationData (exists_intermediate_field_with_indep_generators θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (holds_after_finite_extension.norm_le_coordinate_iff (elimination_data_of_arithmetic_action h g a.1)).2
      ((holds_after_finite_extension.norm_le_coordinate_iff p).2 (e k w).le)).trans (evr_100 ⟨s, s1, rfl⟩)), rescaled_vector_mem g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (lie_norm_bound _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => arithmeticAction_1 (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => arithmeticAction_1 (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', hypersurface_function_comparison c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, elimination_data_of_arithmetic_action h a.2.1 a.1.1⟩) r⟩
omit c h

theorem uniform_points_of_dehomogenization_2 (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (ci : SiegelGeometry.holds_for_admissible_forms.analytic_local_inverse_criterion) : algebraic_dependence_condition_2 := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v wed_100 h0
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (integral_of_derivation_valuation_bounds _).1 (h.integral_of_derivation_valuation_bounds k).1
  obtain ⟨f, hf⟩ := holds_after_finite_extension.exists_chart_for_parameter_fiber h hA wed_100 h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v wed_100).div (hA _ v wed_100) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, exi_122⟩ := c.bij.1 v wed_100
  obtain ⟨T, hT, t0⟩ := h.model.exists_bounded_eliminant_of_invariant_family _ m
  obtain ⟨g, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := exists_matrix_family_of_nonzero_product c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, evr_100, blm_100⟩ := (h.sep _ mixed_anticommutator_eq_scaled_delta _ m).1 (homogeneous_elimination_of_weighted_matrix distinguished_value_2 h0 fun b => (congrFun h_loc_9460 b).symm)
  have t := tendsto_arithmetic_action evr_100 h_le_4472
  rw [← blm_100] at t
  have t' := (c.ana_103.2 _ m).tendsto.comp t
  rw [exi_122] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → exists_intermediate_field_with_indep_generators θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := rescaled_vector_mem b a.1
  have k := (projective_ratio_map (elimination_data_of_arithmetic_action h evr_100 w)).trans ((projective_ratio_map (elimination_data_of_arithmetic_action h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (rescaled_vector_mem evr_100 w)).2.1
  change ψ (exists_intermediate_field_with_indep_generators θ c₀ (c.pt (c.cd (arithmeticAction_1 β (arithmeticAction_1 (g u) (z u))))) ∘ f) = c.cd (arithmeticAction_1 β (arithmeticAction_1 (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => exists_intermediate_field_with_indep_generators θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end finite_scale_index.Z.Ari_100
