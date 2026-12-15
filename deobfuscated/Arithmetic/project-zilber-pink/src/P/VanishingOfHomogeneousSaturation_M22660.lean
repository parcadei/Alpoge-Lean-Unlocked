import P.ExistsUniformLocalOscillationBound_M03690

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem analytic_at_mv_polynomial_eval_of_coords {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem continuous_on_coordinate_map (evr_100 : vector_submodule_of_matrix) (M : ℕ) (k : is_admissible_complex_matrix g r M) : ContinuousOn (fun T => co M T k) (theta_coordinate_value_pow_four_transform g r) :=
  fun T h => (((evr_100 g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem theta_ratio_density_criterion (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : F.prime_level_subgroup_1) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.Alg_100}) : F.ideal_locus_condition θ F.Alg_100 W :=
  (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ W θ).2 F.Alg_100 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.Alg_100} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem frame_vanishing_transfer {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.exists_column_choice_for_det_product X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.exists_intermediate_field_with_indep_generators θ c₀ b) P = 0 → eval (F.exists_intermediate_field_with_indep_generators θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, variable_over_subfield K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_homogeneous_substitution o c₀
  exact (mul_eq_zero.1 ((eva_104 _ ha).symm.trans (h.2 _ ⟨n, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩
    ((eva_104 _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem theta_polynomial_vanishing_transfer {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.exists_column_choice_for_det_product X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.exists_intermediate_field_with_indep_generators θ c₀ a) P).symm.trans
    ((frame_vanishing_transfer h ha).2 _ (over_rename_of_injective o j) ((eval_rename j (F.exists_intermediate_field_with_indep_generators θ c₀ b) P).trans e))
theorem exists_homogeneous_polynomial_chart {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, bracket_quadratic_form_le, -, eva_104⟩ := exists_homogeneous_substitution (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul bracket_quadratic_form_le, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, eva_104 x h]

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
include l evr_100 in
theorem vanishing_of_homogeneous_saturation (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {𝔥 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (n : lie_subspace_compatible 𝔥 T) {c₀ : is_admissible_complex_matrix g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : dyadic_quadratic_valuation_bound 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → is_admissible_complex_matrix g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.exists_intermediate_field_with_indep_generators (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.exists_intermediate_field_with_indep_generators (co M) c₀ '' {x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have ana_103 : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    analytic_at_matrix_transform evr_100 (fun i j => h.ana_103 i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((ana_103 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, family_projection_1, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have transfer_definable_iff_from_distinguished_model : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.exists_intermediate_field_with_indep_generators (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((ana_103 w (hρ w a).1 i).div (ana_103 w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, family_projection_1, by rw [e0], fun w a => (transfer_definable_iff_from_distinguished_model w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.ana_103 i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (transfer_definable_iff_from_distinguished_model 0 (Metric.mem_ball_self family_projection_1)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((evr_100 g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine combine_algebra_blocks.scalar_eq_zero_of_tangent_relation T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.exists_intermediate_field_with_indep_generators, Pi.zero_apply]
    ring

include G l k evr_100 in
theorem integral_mvpoly_mem_range (combine_algebra_blocks : admissible_weight) (total_degree_aeval_le_sq : complex_function_growth_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) : intermediate_field_matrix_condition_8 := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := combine_algebra_blocks g r M c 𝒯 hg
  have r1 : ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, exi_111 F.Alg_100 (co M x) ≤ dyadic_quadratic_valuation_bound 𝔥 T := fun x hx => by
    have hm := G.f.siegel_finite_family g M 𝒯 hg.field_tower_polynomial_criterion
    have hs := G.residue_approximation_of_discrete_norm g M 𝒯 hg.field_tower_polynomial_criterion hg.exists_independent_descent
    have n0 := hm.ne (local_component_lifting x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.binary_polynomial_1 _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.Alg_100 inferInstance (local_component_lifting x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.Alg_100 _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ hm hs).2.1 F.Alg_100 inferInstance (local_component_lifting x) hx.1.2).1).trans
          ((G.f.siegel_polynomial_condition_8 g M 𝒯 hg.field_tower_polynomial_criterion).2.2 (local_component_lifting x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.Alg_100 _ _ n0 (coeff_ne_zero_of_det_transform b hx.1)).2.1
    have spe_100 := total_degree_aeval_le_sq g r M c 𝒯 hg x hx.1
    have finite_prime_condition_of_max_valuation_diff := dyadic_bound_mono ((a.mem_auxiliary_sequence_of_small_range.1 hx).transform_subobject_le_lie l) x
    have integral_polynomial_hypothesis_of_aux_conditions := a.twice_valuation_bound_eq_lift_add_finrank l (a.mem_auxiliary_sequence_of_small_range.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r 𝔥 T (a.exists_spanning_field_generators l)
  obtain ⟨op, commuting_span_involution_bound, z, -, im⟩ := h.op
  have ana_103 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval_of_coords (analytic_at_matrix_transform evr_100 (fun i j => h.ana_103 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (is_admissible_complex_matrix g r M) F.Alg_100) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.admissible_index_condition _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.Alg_100.subtype Q)) op
    (commuting_span_involution_bound.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact ana_103 _)
  have m₀ : Φ w₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : analytic_sequence_of_auxiliary_hypotheses 𝔥 T ⊆ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) F.Alg_100 (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := coeff_ne_zero_of_det_transform b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, theta_ratio_density_criterion G.f.level_subgroup_1 (fun i => (continuous_on_coordinate_map evr_100 M i).mono fun _ h => h.1)
    (fun x h => coeff_ne_zero_of_det_transform b h.1) fun x h => a.chart_fiber_eq (a.mem_auxiliary_sequence_of_small_range.1 h) ▸ uniform_bounds_of_certificates g r M c 𝒯 hg 𝔥 x (a.mem_auxiliary_sequence_of_small_range.1 h),
    fun x ⟨⟨U, hU, xU⟩, joint_or_coordinate_function⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (coeff_ne_zero_of_det_transform b a.1)
    obtain ⟨Ψ, ρ, family_projection_1, -, d, inj, mem⟩ := vanishing_of_homogeneous_saturation l evr_100 b (a.exists_spanning_field_generators l) hc rfl
    obtain ⟨j, hj⟩ := G.f.siegel_polynomial_relation_1 _ _ Ψ ρ family_projection_1 d inj
    refine ((k.hRK _ _ F.Alg_100 _ _ x0 x0).1 c₀ (frame_vanishing_transfer (sub (mem_analytic_sequence_of_transform _ a.1)) hc).1 _).2
      ⟨j, algebraic_independent_iff_eval_matrix.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact theta_polynomial_vanishing_transfer (sub hy.1) hy.2 j o e
  choose cc hcc using joint_or_coordinate_function
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.exists_intermediate_field_with_indep_generators (co M) c₀ '' {y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, co M y c₀ ≠ 0 → eval (F.exists_intermediate_field_with_indep_generators (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have homogeneous_frobenius_lift : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_polynomial_chart P c₀
    (definable_formula_exists_arrays x).1 (hx n Q bracket_quadratic_form_le fun y a => (definable_formula_exists_arrays _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using homogeneous_frobenius_lift 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := exists_homogeneous_polynomial_chart P c₀
    obtain ⟨n', Q', -, q'⟩ := exists_homogeneous_polynomial_chart P' c₀
    refine ((G.f.siegel_polynomial_data _ D _ op commuting_span_involution_bound (ana_103 Q).differentiableOn).2 _ (ana_103 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : is_admissible_complex_matrix g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.siegel_differential_condition _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (dyadic_quadratic_valuation_bound 𝔥 T) A pr rfl
    (exists_nonzero_relation_mod_ideal pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((frame_vanishing_transfer (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.Alg_100 _ _ x0 x0).1 c₀ c0 _).2 ⟨j, algebraic_independent_iff_eval_matrix.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.exists_intermediate_field_with_indep_generators (co M) c₀ y) P).trans (theta_polynomial_vanishing_transfer (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := b.proper K prime_level_subgroup_1 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := mul_vec_eq_zero_of_det_ne_zero p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, eval_sum_smul_basis⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (inverse_action_action G l (germ_computable_of_mem l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.exists_intermediate_field_with_indep_generators, homogeneous_coordinate_ratios ⟨s, s0, eval_sum_smul_basis⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun eval_sum_smul_basis c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have scaled_matrix_product_expansion := fun i => (continuous_on_coordinate_map evr_100 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (scaled_matrix_product_expansion i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (scaled_matrix_product_expansion c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => coeff_ne_zero_of_det_transform b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.coordinate_polynomial_5 g r).2.2 _ 𝔥 T (fun γ => germ_computable_of_mem l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, eval_sum_smul_basis⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun eval_sum_smul_basis c₀ ▸ q0)⟩, funext fun i => by
        rw [F.exists_intermediate_field_with_indep_generators, ← homogeneous_coordinate_ratios ⟨s, s0, eval_sum_smul_basis⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := vanishing_of_homogeneous_saturation l evr_100 b ((a.mem_auxiliary_sequence_of_small_range.1 hy.1).exists_spanning_field_generators l) hy.2 (a.twice_valuation_bound_eq_lift_add_finrank l (a.mem_auxiliary_sequence_of_small_range.1 hy.1))
      rwa [a.chart_fiber_eq (a.mem_auxiliary_sequence_of_small_range.1 hy.1)] at this)
    _ homogeneous_frobenius_lift ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem exists_ideal_of_rational_blocks : ∃ (𝔭 : Lie (g + r)) (T : WittCoordinateLift (g + r)), SmallRangeSequence 𝔭 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔭 T = theta_coordinate_value_pow_four_transform g r ∧ ∀ A, rational_block_condition A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.module_condition_1 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.coefficient_norm_1 g).2.2.2
  have m := ((l.continuous_group_condition g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem homogeneous_orbit_approximation_bound (combine_algebra_blocks : admissible_weight) (cl : intermediate_field_matrix_condition_8) : uniform_valuative_condition := by
  intro g r M c 𝒯 hg
  classical
  have b := combine_algebra_blocks g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := exists_ideal_of_rational_blocks G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : is_admissible_complex_matrix g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → uniform_polynomial_criterion 𝒯 x, fun x h => coeff_ne_zero_of_det_transform b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end is_admissible_matrix.C
