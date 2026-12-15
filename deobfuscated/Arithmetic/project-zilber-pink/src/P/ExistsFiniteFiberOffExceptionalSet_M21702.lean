import P.VanishingOfHomogeneousSaturation_M22660

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PolynomialSpecialization_18
open SiegelGeometry is_admissible_matrix.C Filter Topology MvPolynomial Matrix
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (f : ComplexMatrixHypotheses) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (b : ThetaMonodromyCriterion g r M 𝒯) {𝔩 : Lie (g + r)} {T : WittCoordinateLift (g + r)}
include f in
theorem analytic_comp_along_curve {D Φ Ξ} (h : ConvexWittChart 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  analytic_at_matrix_transform f.hB1 (fun i j => h.ana_103 i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem scalar_eq_zero_of_tangent_relation {D Φ Ξ} (h : ConvexWittChart 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => exists_intermediate_field_with_indep_generators (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ theta_coordinate_value_pow_four_transform g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have ana_103 := analytic_comp_along_curve (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((ana_103 c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.ana_103 i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((ana_103 i).div (ana_103 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => exists_intermediate_field_with_indep_generators (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.scalar_eq_zero_of_tangent_relation _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, exists_intermediate_field_with_indep_generators, Pi.zero_apply]
    ring
include G l b in
theorem exists_finite_valuation_cover_2 (n : lie_subspace_compatible 𝔩 T) (witt_linear_map : ∀ {K}, K ⊆ theta_coordinate_value_pow_four_transform g r → IsCompact K → {Z | (∃ γ, laurent_series_compatible γ ∧ Z = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ theta_coordinate_value_pow_four_transform g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ theta_coordinate_value_pow_four_transform g r ∩ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators (co M) c x), ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T, co M z c ≠ 0 → exists_intermediate_field_with_indep_generators (co M) c z = u → ∃ p ∈ K, HomogeneousEliminationData (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, joint_or_coordinate_function⟩ := b.off x m
  choose cc hc using joint_or_coordinate_function
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := b.proper K prime_level_subgroup_1 fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ iterated_ratio_analytic_criterion g r M, Z = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((witt_linear_map s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨germ_computable_of_mem l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨mixed_anticommutator_eq_scaled_delta, y2⟩
    obtain ⟨𝔪, e⟩ := exists_rational_local_matrix_data G γ 𝔩
    have t := (transfer_lie_bounds G l (germ_computable_of_mem l u) e).2.2 T n.1
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := t.2.2.1.ge ((l.analytic_continuity_2 g r _ _ (t.1 n)).2.2.1 y (s1 mixed_anticommutator_eq_scaled_delta) (t.2.2.1 ▸ y2))
    exact ⟨s1 mixed_anticommutator_eq_scaled_delta, γ, u, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := mul_vec_eq_zero_of_det_ne_zero z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ arithmeticAction_1 γ⁻¹.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T := ⟨_, hz, inverse_action_action G l (germ_computable_of_mem l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem exi_113 {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ exists_valuation_comparison_family θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem local_orbit_comparison (g : ℕ) : ThresholdIndexedPath fun M => ∀ r (𝔩 : Lie (g + r)) T, lie_subspace_compatible 𝔩 T → ∃ s, ∀ z ∈ theta_coordinate_value_pow_four_transform g r,
    (∀ f ∈ exists_valuation_comparison_family (co M), (∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T, f y = 0) → f z = 0) → ∃ δ : GermExpressionBound (g + r), (lie_subspace_compatible 𝔩 (arithmeticAction_1 δ.1 s) ∧ dyadic_quadratic_valuation_bound 𝔩 (arithmeticAction_1 δ.1 s) = dyadic_quadratic_valuation_bound 𝔩 T) ∧
      ∃ γ ∈ iterated_ratio_analytic_criterion g r M, arithmeticAction_1 γ.1 z ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (arithmeticAction_1 δ.1 s) := ThresholdIndexedPath.mono (f.admissible_polynomial g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.module_condition_1 g r).2.1
  have m := (q T n.1).1.small_range_inf_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : bounded_doubled_coordinates g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.special_linear g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (definable_formula_exists_arrays z hz s s2.1).1 fun P hP => (bracket_quadratic_form_le P hP).2.elim fun k hk =>
    h _ (exi_113 (co M) (co M s) hk) fun y hy => (definable_formula_exists_arrays y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [one_matrix_action, one_matrix_action]
      exact ⟨m.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le T hy), s2, ((l.analytic_continuity_2 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.analytic_continuity_2 g r 𝔩 _ ((((l.module_condition_1 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.transform_subobject_le_lie l).trans inf_le_right))).2.1 _ curve_point_vanishing_of_fiber_hypotheses
  have e := (l.modular_compatibility_1 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 curve_point_vanishing_of_fiber_hypotheses c2).2.1
  rw [s2.twice_valuation_bound_eq_lift_add_finrank l c2, m.twice_valuation_bound_eq_lift_add_finrank l c1, ← (l.modular_compatibility_1 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (mem_analytic_sequence_of_transform 𝔩 c1.1)⟩
end is_admissible_matrix.PolynomialSpecialization_18
