import P.DetRenameUpdateEqUpdateRow_M98473
import P.GeneratedLeOfSubset_M15673
import P.ValuationBoundOfDerivationStability_M81363
import P.PairingConditionOfAbsDetLe_M58197
import P.AevalSmulOfHomogeneous_M19784
import P.ExistsSupportSystem_M16547
import P.AnalyticDifferentialConditionHolds_M50568
import P.ExistsProductRatioPreservingChoice_M76796
import P.GradedFractionGenerators_M28067

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open Matrix MvPolynomial Filter Topology Metric finite_scale_index ArithmeticMatrix.A PeriodDomainRepresentation
open SiegelGeometry.holds_for_admissible_forms (sym scalar_tower_polynomial_comparison has_polynomial_relation_on)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators exists_valuation_comparison_family)

theorem analytic_coordinate_of_product_ne_zero {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, has_polynomial_relation_on D a (exists_intermediate_field_with_indep_generators θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : has_polynomial_relation_on D a (coe_div_eq_coeff_div θ c 𝒰 · o) := by
  have e : ∀ x, eval (exists_intermediate_field_with_indep_generators θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [exists_intermediate_field_with_indep_generators, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := holds_after_finite_extension.lie_extension_compatibility _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, coe_div_eq_coeff_div, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : PeriodDomainRepresentation g} (G : SignedConeAction B r L M)
theorem combined_coordinates_mem_range {v} (h : v ∈ G.exists_iterate_stable_prime_subset.X) : G.field_range_le_of_ratios_generate v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem exists_preimage_of_mem_chart {z} (h : z ∈ B.X r) : ∃ v ∈ G.exists_iterate_stable_prime_subset.X, G.field_range_le_of_ratios_generate v = z :=
  have e := SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric h.1.1
  ⟨Sum.elim (scalar_tower_polynomial_comparison z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem analytic_at_chart_transition {v} (h : v ∈ G.exists_iterate_stable_prime_subset.X) : AnalyticAt ℂ (fun v => smooth_transition_chain_rule (G.field_range_le_of_ratios_generate v)) v :=
  analytic_at_sum_elim (.pi fun p => SiegelGeometry.holds_for_admissible_forms.analytic_at_sym_entry (analytic_at_precomposition _ v) p.1 p.2) (analytic_at_comp_reindex (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (matrix_transformation_group n) := Units.val_injective.countable

theorem analytic_coordinate_estimate (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (exi_119 : relation_witness_polynomial_condition) {c h_arg_1246} (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.Num_100 g M c h_arg_1246) (G : SignedConeAction B r M M) {κ : Type} [Fintype κ]
    {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯 h_arg_14064} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (h_loc_22041 : Θ = exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion (B.X r) Θ h_arg_14064)
    {W W' c₀ l y} (hW : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family Θ) W) (hW' : SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family Θ) W') (exists_bezout_on_zero_locus : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (exists_spanning_field_generators : lie_subspace_compatible l y) (local_orbit_comparison : W ⊆ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l y)) : ∃ l' y', lie_subspace_compatible l' y' ∧ dyadic_quadratic_valuation_bound l' y' = dyadic_quadratic_valuation_bound l y ∧
      analytic_sequence_of_auxiliary_hypotheses l' y' ⊆ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l y) ∧ ∃ (i : Fin (SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family Θ) W) → _) (s : (Fin (SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family Θ) W) → ℂ) → holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset),
      AnalyticAt ℂ s 0 ∧ G.field_range_le_of_ratios_generate (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.exists_iterate_stable_prime_subset.X ∧ G.field_range_le_of_ratios_generate (s τ) ∈ W ∩ analytic_sequence_of_auxiliary_hypotheses l' y') ∧
        ∀ k, exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate (s τ)) (i k) = exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate (s 0)) (i k) + τ k := by
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, ny⟩ := Set.not_subset.1 exists_bezout_on_zero_locus
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (h_loc_22041 ▸ h0 mixed_anticommutator_eq_scaled_delta x1 ny :)
  obtain ⟨h_arg_651, s0, s1⟩ := is_admissible_matrix.holds_for_admissible_forms.exists_support_system ((a.b.adm_100 g r M c _ g_of_lefschetz_and_symmetric_operators).off _ x1.1)
  obtain ⟨T, hT, h_arg_438, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := holds_after_finite_extension.ultrametric_theta_torsion_criterion hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨h_arg_7697, h_loc_13438, hx₁⟩, mu, z₁⟩ := (is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_holds_3 a.G.f.matrix_nondegenerate a.l.group_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 a.l.module_condition_1 j.analytic_criterion a.b.adm_100 a.b.intermediate_field_matrix_2 is_admissible_matrix.holds_for_admissible_forms.P.analytic_finite_family_condition_1
    is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_holds_7 a.homogeneous_relation_matrix g r M c _ g_of_lefschetz_and_symmetric_operators).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := exists_cone_parameters G.c M
  obtain ⟨U₂, h_arg_14660, h_arg_1811, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ θ 𝒯 hM hB T hT h_arg_438 s2 _ mul_vec_eq_zero_of_det_ne_zero
  have def_101 : ∀ z, z ∈ coordinate_locus (B.X r) Θ (h_arg_651 ×ˢ h_arg_438) ↔ z.1 ∈ coordinate_locus (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) h_arg_651 ∧ z.2 ∈ coordinate_locus B.D.X θ h_arg_438 := fun z => by
    simp only [coordinate_locus, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, h_loc_22041, exists_generators_with_coordinate_ratios, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, mul_vec_eq_zero_of_det_ne_zero⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, ist_100, hx, P₀, -, hP⟩ : ∃ V : holds_after_finite_extension.siegel_uniformization_1 G.exists_iterate_stable_prime_subset _, (∀ v, v ∈ V.Ω ↔ v ∈ G.exists_iterate_stable_prime_subset.X ∧ G.field_range_le_of_ratios_generate v ∈ coordinate_locus (B.X r) Θ (h_arg_651 ×ˢ h_arg_438)) ∧
      (∀ v, V.x v = Sum.elim (coe_div_eq_coeff_div (is_admissible_matrix.co M) c₀.1 h_arg_651 (G.field_range_le_of_ratios_generate v).1) (coe_div_eq_coeff_div θ c₀.2 h_arg_438 (G.field_range_le_of_ratios_generate v).2)) ∧ ∃ P, holds_after_finite_extension.uniformization_ideal_condition V P := by
    obtain ⟨v, m, rfl⟩ := exists_preimage_of_mem_chart G x1
    have m1 := h_loc_13438.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have dot_product_singleton_words := h_arg_1811.ge (show v ∘ .inr ∈ _ from ⟨m.2, determinant_product_equations_of_pos⟩)
    exact ⟨det_rename_update_eq_update_row mu h_arg_7697 compatible_lift_of_unit_eval h_arg_14660, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (h_arg_1811.le h.2).1⟩, (def_101 _).2 ⟨h_loc_13438.le h.1, (h_arg_1811.le h.2).2⟩⟩,
      fun h => ⟨h_loc_13438.ge ((def_101 _).1 h.2).1, h_arg_1811.ge ⟨h.1.2, ((def_101 _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, dot_product_singleton_words⟩).elim fun _ q => exists_uniformization_ideal_of_preconnected mu h_arg_7697 compatible_lift_of_unit_eval h_arg_14660 p q cn ⟨v, m1, dot_product_singleton_words⟩⟩
  clear h_arg_7697 h_loc_13438 hx₁ mu z₁ h_arg_14660 h_arg_1811 hx₂ cn z₂ U₁ U₂ compatible_lift_of_unit_eval h₁ h₂
  have e1 : ∀ v, exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, h_loc_22041]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : holds_after_finite_extension.siegel_uniformization_1 G.exists_iterate_stable_prime_subset (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate v)), V.isOpen, V.valuation_compatibility_holds_2, fun γ c v m =>
    ⟨(V.der_100 γ c v m).1, by simp only [e1, (V.der_100 γ c v m).2]⟩, fun v m => analytic_at_sum_elim (V.ana_103 v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.ana_103 v m) _).mul (analyticAt_pi_iff.1 (V.ana_103 v m) _)),
    fun v m => (V.scalar_eq_zero_of_tangent_relation v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (real_linear_combination .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ h_arg_651 ×ˢ h_arg_438 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, mul_vec_eq_zero_of_det_ne_zero⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.field_range_le_of_ratios_generate v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((ist_100 v).1 m).2.2 _ m0
  have polynomial_compatibility_6 : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.field_range_le_of_ratios_generate v ∈ W})) → G.field_range_le_of_ratios_generate v ∈ W := fun v m h =>
    f2.ge ⟨((ist_100 v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.field_range_le_of_ratios_generate v) c₀)⁻¹ ^ k * eval (Θ (G.field_range_le_of_ratios_generate v)) F := fun v =>
        (finite_scale_index.G.eval_eval_rename _ _ F).trans ((congrArg (eval · F) (finite_scale_index.G.div_eq_of_sub_lt_inv_sq _ _ _)).trans (finite_scale_index.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have int_109 : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.field_range_le_of_ratios_generate v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, local_pair_relation, hR⟩ := holds_after_finite_extension.projective_image_of_observable_filtration a.G.f.complex_norm_data a.G.f.siegel_field a.G.f.siegel_finiteness holds_after_finite_extension.joint_observable_filtration_holds local_congruence_of_intertwining hW hW' m0
    ⟨hy1, (def_101 _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, determinant_product_equations_of_pos⟩⟩ ny
  generalize SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family Θ) W = d at i t1 t2 R local_pair_relation hR ⊢
  have matrix_submodule_bound_combined : ∀ o, has_polynomial_relation_on {v ∈ V.Ω | G.field_range_le_of_ratios_generate v ∈ W} (fun v => exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate v) k = φ v) => (show has_polynomial_relation_on {v ∈ V.Ω | G.field_range_le_of_ratios_generate v ∈ W} (fun v => exists_intermediate_field_with_indep_generators Θ c₀ (G.field_range_le_of_ratios_generate v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((ist_100 v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst h_loc_22041
    rintro ((o | o) | k)
    exacts [analytic_coordinate_of_product_ne_zero (θ := fun v => is_admissible_matrix.co M (G.field_range_le_of_ratios_generate v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((def_101 _).1 ((ist_100 v).1 m.1).2).1.2) o,
      analytic_coordinate_of_product_ne_zero (θ := fun v => θ (G.field_range_le_of_ratios_generate v).2) mul_vec_eq_zero_of_det_ne_zero (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((def_101 _).1 ((ist_100 v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨wei_121, σ, b⟩ := holds_after_finite_extension.uniformization_zero_locus_coordinates holds_after_finite_extension.analytic_continuity_holds holds_after_finite_extension.constraint_indicator_product_2 holds_after_finite_extension.binary_cubic_value_holds V' int_109 (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := exists_preimage_of_mem_chart G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(ist_100 v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (matrix_submodule_bound_combined o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := int_109 u
      exact h.2 v ⟨m, polynomial_compatibility_6 v m u⟩⟩
  obtain ⟨ρ, family_projection_1, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have evr_100 := fun w u => (ist_100 _).1 (b w u).2.1
  have blm_100 := fun w u => polynomial_compatibility_6 _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M => ((height_bound_of_valuation_bounds g r B).1 p.1 (is_admissible_matrix.germ_computable_of_mem a.l p.1.2) p.2 (generated_le_of_subset x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y exists_spanning_field_generators
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := exi_119 g r B _ (ball wei_121 ρ) (fun w => G.field_range_le_of_ratios_generate (σ w)) (Set.range fun p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M =>
    aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self family_projection_1⟩)
    (fun w u => (analytic_at_chart_transition G (evr_100 w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (evr_100 w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨wei_121, mem_ball_self family_projection_1, mem_of_superset (ball_mem_nhds _ family_projection_1)
      fun w u => (local_orbit_comparison (blm_100 w u)).elim fun γ ⟨c1, δ, c2, z, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation.symm⟩⟩
  obtain ⟨l', c1, -, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := tr p
  obtain ⟨w, tez_100, twm_100⟩ := _root_.mem_closure_iff.1 (finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.dense_aeval_ne_zero local_pair_relation wei_121) _ isOpen_ball (mem_ball_self family_projection_1)
  refine ⟨l', _, c1, curve_point_vanishing_of_fiber_hypotheses, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w tez_100).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => twm_100 ((congrArg (eval · R) (b w tez_100).2.2.2.symm).trans (hR _ ⟨blm_100 w tez_100, (evr_100 w tez_100).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds tez_100)).mono fun τ u =>
      ⟨⟨(evr_100 _ u).1, blm_100 _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w tez_100).2.2.2 k).symm)⟩⟩
end ArithmeticMatrix.G
