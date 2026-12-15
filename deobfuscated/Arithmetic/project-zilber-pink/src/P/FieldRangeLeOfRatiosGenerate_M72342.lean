import P.RationalAdjointSpan_M57200
import P.LinearFactorPowDvdOfWeightGap_M69060
import P.ExistsProductRatioPreservingChoice_M76796
import P.GradedFractionGenerators_M28067
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
open is_admissible_matrix.holds_for_admissible_forms.P (analytic_coordinates_reindex coordinate_condition_reindex vanishing_transfers_to_residue_polynomial)

theorem exists_polynomial_relation_of_etale (finite_index_condition_51 : analytic_comparison_property) (polynomial_compatibility_14 : symplectic_action_continuity_condition) (f1 : constraint_indicator_product) (f2 : joint_observable_filtration) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) : arithmetic_polynomial_degree_condition_2 := by
  intro G m _ U P f int_109 j
  rcases U.Ω.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_ne_zero, by simp [h0]⟩
  obtain ⟨s, s1, s2⟩ := (finite_index_condition_51 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (int_109.2 ▸ h0.image _)
  let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
  have t1 : analytic_coordinates_on (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := analytic_coordinates_reindex s1 s.equivFin.symm
  have t2 : ∀ j, has_polynomial_relation_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
    coordinate_condition_reindex (s2 j) s.equivFin.symm
  choose R local_pair_relation hR using t2
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [local_pair_relation j, j.elim])
  have bracket_quadratic_form_le : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    vanishing_transfers_to_residue_polynomial k (hR j z hz)
  obtain ⟨wei_121, σ, evr_100, blm_100⟩ := map_ring_bifiltration_exp_mul_exp G m _ U Q _ i (by
    simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) int_109.2.subset bracket_quadratic_form_le fun w hw => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
      t1 bracket_quadratic_form_le w hw
    exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
  have le : s.card ≤ Fintype.card (right_index_finset G) := by
    have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) wei_121) wei_121 :=
      (analyticAt_fst.comp evr_100).differentiableAt.hasFDerivAt
    have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.ana_103 _ blm_100.self_of_nhds.1.2.1) (i a)
      ).differentiableAt.hasFDerivAt
    have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) wei_121 d2 d1).unique
      ((hasFDerivAt_id wei_121).congr_of_eventuallyEq (blm_100.mono fun w hw => hw.2.2))
    have ist_101 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) wei_121) := fun a b k => by
      have e1 := congrArg (fun L => L a) d3
      have e2 := congrArg (fun L => L b) d3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ k
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) wei_121).toLinearMap) ist_101
  obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (right_index_finset G)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨T, adjoint_relation_of_local_coordinates, hT⟩ := (f2 m _ P i int_109.1 t1 fun j => ⟨R j, local_pair_relation j, hR j⟩).2
    fun a => MvPolynomial.X ((k a).elim j f)
  refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => adjoint_relation_of_local_coordinates
    (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
      (map_zero _).symm)), fun v wed_100 => ?_⟩
  have map_zeta_ratio_inv_action := (MvPolynomial.mem_zeroLocus_iff.1 (int_109.2.superset ⟨v, wed_100, rfl⟩)) _ hT
  rw [residue_weighted_subobject, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← map_zeta_ratio_inv_action,
    MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext a
  rcases h : k a with _ | p <;> simp [h]

variable {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {M : ℕ}
theorem mem_of_eq_on_domain {f f' : complex_coordinate_condition D.n ℝ → ℂ} (h : f ∈ D.affine_pullback_mem) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.affine_pullback_mem :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y hy => (e y hy).trans (x.2 y hy)⟩, h.2.imp fun _ x => x.imp fun _ z y hy => e y hy ▸ z y hy⟩
theorem cone_transform_condition.field_range_le_of_ratios_generate {a ρ LocalConjugateCompatibility IsTerm} (h : cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm) (γ : D.norm_kronecker_eq_mul M) {v} (wed_100 : v ∈ c.Ω) : c.pt (a γ v) = arithmeticAction_1 γ.1 (c.pt v) := by
  rw [(h.1 γ v).1, (c.bij.2 _ (NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (NaturalScalarFamilyCondition.admissible_of_mem_level γ.2) (c.bij.1 v wed_100).1)).2.1]
theorem HomogeneousConePresentation.co (c : HomogeneousConePresentation D) {v} (wed_100 : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v wed_100).1).2.2, (c.bij.1 v wed_100).2]
theorem is_compact_norm_constraint {A κ : Type} [TopologicalSpace A] [T2Space A] [Fintype κ] {K : Set A} (hK : IsCompact K) {f : A → κ → ℂ}
    (hf : ContinuousOn f K) (𝒰 : Finset κ) (C : ℝ) : IsCompact {p ∈ K | ∀ k ∈ 𝒰, ‖f p‖ ≤ C * ‖f p k‖} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed (t := {x : κ → ℂ | ∀ k ∈ 𝒰, ‖x‖ ≤ C * ‖x k‖}) hK.isClosed (by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) (by fun_prop))) fun _ h => h.1
theorem coord_ne_zero_of_norm_le {κ : Type} [Fintype κ] {x : κ → ℂ} {C : ℝ} {k : κ} (h : ‖x‖ ≤ C * ‖x k‖) (n : x ≠ 0) : x k ≠ 0 := fun e =>
  n (norm_le_zero_iff.1 (by rwa [e, norm_zero, mul_zero] at h))
theorem norm_le_coordinate_iff {κ : Type} [Fintype κ] {x y : κ → ℂ} (p : HomogeneousEliminationData x y) {C : ℝ} {k : κ} : ‖y‖ ≤ C * ‖y k‖ ↔ ‖x‖ ≤ C * ‖x k‖ := by
  obtain ⟨s, hs, rfl⟩ := p
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 hs)]
theorem cone_extension_bound (c : HomogeneousConePresentation D) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} {T 𝒰 : Finset κ} (hT : T ∈ 𝒯)
    (s : T ⊆ 𝒰) (C : ℝ) {a : D.CompactDomainData} {Θ} (e : a.Ext M θ 𝒯 Θ) (n : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ R : ℝ, ∀ y ∈ a.set, (∀ k ∈ 𝒰, ‖θ y‖ ≤ C * ‖θ y k‖) → ‖y‖ ≤ R := by
  obtain ⟨e1, e2, η, eta_pos, spe_100⟩ := e
  obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨b, hb⟩ := (is_compact_norm_constraint ((isCompact_closedBall _ _).prod (a.exists_finite_valuation_cover_2.1.image_of_continuousOn
    ((((continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.ana_103.2).congr
      fun y hy => (c.bij.2 y hy).2.2.symm).mono a.exists_finite_valuation_cover_2.2))) e1.continuousOn 𝒰 C).exists_bound_of_continuousOn
    (f := fun p j => (p.1 j)⁻¹) (continuousOn_pi.2 fun j => ContinuousOn.inv₀ (by fun_prop) fun p hp z =>
      Finset.prod_ne_zero_iff.2 (fun k hk => coord_ne_zero_of_norm_le (hp.2 k (s hk)) (n p hp.1)) (e2 p hp.1 T hT ⟨j, z⟩))
  refine ⟨B + ∑ j, M * b / 2 * ‖fun i => (a.N j i : ℝ)‖, fun y ⟨t, t0, x, hx, tr⟩ h => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have quadratic_forms_eq_sum_embeddings : ∀ j, ‖SiegelGeometry.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [← Complex.norm_exp_ofReal, SiegelGeometry.ex]
    congr 2
    push_cast
    field_simp
    simp
  have p := (spe_100 x hx).self_of_nhdsWithin (a.exists_finite_valuation_cover_2.2 hx) _ y (fun j => by simpa using (neg_neg_of_pos eta_pos).trans_le (t0 j)) tr
  have k := hb _ ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (quadratic_forms_eq_sum_embeddings j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (div_nonneg (t0 j) M0.le))))), x, hx, rfl⟩,
    fun k hk => (norm_le_coordinate_iff p).1 (h k hk)⟩
  refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) (norm_sum_le_of_le _ fun j _ => ?_))
  have shifted_commutator_sandwich_eq_zero := (norm_le_pi_norm _ j).trans k
  rw [norm_inv, quadratic_forms_eq_sum_embeddings, ← Real.exp_neg, neg_neg] at shifted_commutator_sandwich_eq_zero
  have mul_106 := Real.add_one_le_exp (Real.pi * (t j / M))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := le_mul_of_one_le_left (div_nonneg (t0 j) M0.le) (one_le_two.trans Real.two_le_pi)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (t0 j) zero_le_two)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀' M0).1 (by linarith)) zero_le_two) (norm_nonneg _)

theorem exists_chart_for_parameter_fiber {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (hB : D.Base M θ 𝒯)
    (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {c₀ : κ} {v} (wed_100 : v ∈ c.Ω) (h0 : θ (c.pt v) c₀ ≠ 0) :
    ∃ f : Fin c.N → κ, Function.Injective (fderiv ℂ (fun y p => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) (f p)) v) := by
  classical
  obtain ⟨pri_108, -, -, inj, -⟩ := c.op
  have hR : ∀ k, DifferentiableAt ℂ (fun y => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) k) v := fun k =>
    ((hA k v wed_100).div (hA c₀ v wed_100) h0).differentiableAt
  obtain ⟨f, hf⟩ := exists_separating_subfamily
    (fun k => (fderiv ℂ (fun y => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) k) v : (Fin c.N → ℂ) →ₗ[ℂ] ℂ)) fun z hz => by
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((show ContinuousAt (fun t : ℂ => v + t • z) 0 by
        fun_prop).eventually (pri_108.mem_nhds (by simpa using wed_100)))
      have m : ∀ t ∈ ball (0 : ℂ) 1, v + t • (ε : ℂ) • z ∈ c.Ω := fun t ht => by
        rw [smul_smul]
        refine hε _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, Complex.norm_of_nonneg ε0.le]
        exact mul_lt_of_lt_one_left ε0 (mem_ball_zero_iff.1 ht)
      replace hz : ∀ k, fderiv ℂ (fun y => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) k) v ((ε : ℂ) • z) = 0 := fun k => by
        rw [map_smul]; exact smul_eq_zero_of_right _ (hz k)
      refine (smul_eq_zero.1 (?_ : (ε : ℂ) • z = 0)).resolve_left (ofReal_ne_zero.2 ε0.ne')
      generalize (ε : ℂ) • z = w at m hz
      by_contra wei_121
      have d : ∀ s, HasDerivAt (fun t : ℂ => v + t • w) w s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const w).const_add v
      have h_le_1636 : ∀ i s, HasDerivAt (fun t : ℂ => (c.B *ᵥ (v + t • w)) i) ((c.B *ᵥ w) i) s := fun i s => by
        simpa [mulVec_add, mulVec_smul] using ((hasDerivAt_id s).mul_const ((c.B *ᵥ w) i)).const_add ((c.B *ᵥ v) i)
      refine wei_121 (inj (funext fun i => ((h_le_1636 i 0).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds 0 one_pos)
        fun t ht => congrFun (c.co (m t ht)) i)).deriv.symm.trans ((hB.scalar_eq_zero_of_tangent_relation (fun t => c.pt (v + t • w)) ⟨fun i t ht =>
          (h_le_1636 i t).differentiableAt.differentiableWithinAt.congr (fun s hs => congrFun (c.co (m s hs)) i)
            (congrFun (c.co (m t ht)) i), fun t ht => (c.bij.1 _ (m t ht)).1, 1 / 2, by norm_num, fun e => wei_121 ?_⟩
          (fderiv ℂ (fun y => θ (c.pt y) c₀) v w / θ (c.pt v) c₀) (fun k => ?_) i).trans (by simp))))
      · have := congrArg c.cd e
        rw [(c.bij.1 _ (m _ (by norm_num))).2, (c.bij.1 _ (m _ (by norm_num))).2] at this
        simpa using this
      · have h3 : (fun y => θ (c.pt y) k) =ᶠ[𝓝 v] (fun y => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt y) k) * fun y => θ (c.pt y) c₀ :=
          ((hA c₀ v wed_100).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        refine ((hA k v wed_100).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)).deriv.trans ?_
        rw [h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v wed_100).differentiableAt]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz, zero_smul, add_zero]
        unfold SiegelGeometry.F.exists_intermediate_field_with_indep_generators
        ring
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p

theorem exists_eventual_simultaneous_approximation (hc : Lie.bounded_convex_lie_chart_laws) : uniform_bounds_of_derivative_and_valuation := by
  intro analytic_finite_family_condition_1 bracket_map_of_fixed_vector dyadic_quadratic_valuation_bound D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval κ _ θ 𝒯 hM hB T hT 𝒰 h_loc_15320 c₀ hc₀
  classical
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  obtain ⟨pri_108, h_le_1258, -⟩ := c.op
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (integral_of_derivation_valuation_bounds _).1 (hB.integral_of_derivation_valuation_bounds k).1
  have exists_chart_for_parameter_fiber := fun v => exists_chart_for_parameter_fiber (v := v) (c₀ := c₀) hB hA
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, θ (c.pt v) k) c.Ω := fun v wed_100 =>
    Finset.analyticAt_fun_prod _ fun k _ => hA k v wed_100
  have eΩ : c.Ω ∩ c.pt ⁻¹' coordinate_locus D.X θ 𝒰 = {v ∈ c.Ω | ∏ k ∈ 𝒰, θ (c.pt v) k ≠ 0} :=
    Set.ext fun v => and_congr_right fun wed_100 => and_iff_right (c.bij.1 v wed_100).1
  have eva_108 : ∀ v ∈ c.Ω ∩ c.pt ⁻¹' coordinate_locus D.X θ 𝒰, θ (c.pt v) c₀ ≠ 0 := fun v wed_100 => Finset.prod_ne_zero_iff.1 wed_100.2.2 _ hc₀
  have pr : ∀ γ, ∀ v ∈ c.Ω, HomogeneousEliminationData (θ (c.pt v)) (θ (c.pt (a γ v))) := fun γ v wed_100 =>
    (hB.sep _ (c.bij.1 v wed_100).1 _ (c.bij.1 _ ((h₁ v wed_100).2 γ).1).1).2 ⟨γ.1, γ.2, compatible_lift_of_unit_eval.field_range_le_of_ratios_generate γ wed_100⟩
  refine ⟨⟨⊤, c.Ω ∩ c.pt ⁻¹' coordinate_locus D.X θ 𝒰, fun v => coe_div_eq_coeff_div θ c₀ 𝒰 (c.pt v), eΩ ▸ isOpen_iff_mem_nhds.2 fun v wed_100 =>
      Filter.Eventually.and (pri_108.mem_nhds wed_100.1) ((hπ v wed_100.1).continuousAt.eventually_ne wed_100.2), fun _ _ _ wed_100 => wed_100.1,
    fun γ _ v wed_100 => ?_, fun v wed_100 => analyticAt_pi_iff.2 ?_,
    fun v wed_100 => (exists_chart_for_parameter_fiber v wed_100.1 (eva_108 v wed_100)).elim fun f hf => ⟨fun p => some (f p), hf⟩, fun K hK => ?_⟩, rfl, rfl, rfl,
    fun v wed_100 v' hv' h => ?_, eΩ ▸ analytic_finite_family_condition_1 _ _ _ pri_108 h_le_1258 hπ, fun h0 => ?_, fun v wed_100 => exists_chart_for_parameter_fiber v wed_100.1 (eva_108 v wed_100)⟩
  · rw [act_on_analytic_coordinates_eq γ wed_100.1]
    obtain ⟨h3, h4⟩ := exists_product_ratio_preserving_choice c₀ 𝒰 (pr γ v wed_100.1)
    exact ⟨⟨((h₁ v wed_100.1).2 γ).1, (c.bij.1 _ ((h₁ v wed_100.1).2 γ).1).1, h3 wed_100.2.2⟩, h4⟩
  · rintro (_ | k)
    exacts [((hA c₀ v wed_100.1).pow _).div (hπ v wed_100.1) wed_100.2.2, (hA k v wed_100.1).div (hA c₀ v wed_100.1) (eva_108 v wed_100)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨𝒞, fin, local_orbit_comparison, low⟩ := hB.low
    choose! b hb using fun a ha => (low a ha).elim fun Θ x => cone_extension_bound c hM hT h_loc_15320 ((2 + R) ^ (𝒰.card + 1)) x.1 x.2
    obtain ⟨b₀, evr_100⟩ := (fin.image b).bddAbove
    have sub : c.cd '' (closedBall 0 b₀ ∩ D.X) ⊆ c.Ω := by rintro _ ⟨y, hy, rfl⟩; exact (c.bij.2 y hy.2).1
    refine ⟨_, fun v wed_100 => ⟨sub wed_100.1, (c.bij.1 v (sub wed_100.1)).1, Finset.prod_ne_zero_iff.2 fun k hk =>
      coord_ne_zero_of_norm_le (wed_100.2 k hk) (hB.model.ne _ (c.bij.1 v (sub wed_100.1)).1)⟩, is_compact_norm_constraint (f := fun v => θ (c.pt v))
      (((isCompact_closedBall 0 b₀).inter_right (hc _ _ _ D.mem).2.2.2.1).image_of_continuousOn
        (c.ana_103.2.mono Set.inter_subset_right)) (continuousOn_pi.2 fun k => (hA k).continuousOn.mono sub) 𝒰
      ((2 + R) ^ (𝒰.card + 1)), fun v wed_100 hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, m⟩ := local_orbit_comparison _ wed_100.2.1
    have le : ∀ k ∈ 𝒰, ‖θ (c.pt (a ⟨γ, hγ⟩ v))‖ ≤ (2 + R) ^ (𝒰.card + 1) * ‖θ (c.pt (a ⟨γ, hγ⟩ v)) k‖ := fun k hk =>
      (norm_le_coordinate_iff (pr _ v wed_100.1)).2 (((theta_norm_bounds hc₀ wed_100.2).2 k hk).trans (by gcongr; exact hR _ hx))
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [act_on_analytic_coordinates_eq _ wed_100.1]
    exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 ((hb q hq _ m (compatible_lift_of_unit_eval.field_range_le_of_ratios_generate ⟨γ, hγ⟩ wed_100.1 ▸ le)).trans (evr_100 ⟨q, hq, rfl⟩)),
      NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (NaturalScalarFamilyCondition.admissible_of_mem_level hγ) wed_100.2.1⟩, (compatible_lift_of_unit_eval.1 ⟨γ, hγ⟩ v).1.symm⟩, le⟩
  · obtain ⟨γ, hγ, h1⟩ := (hB.sep _ wed_100.2.1 _ hv'.2.1).1 ⟨θ (c.pt v') c₀ / θ (c.pt v) c₀,
      div_ne_zero (eva_108 _ hv') (eva_108 _ wed_100), funext fun k => by
        have h3 : θ (c.pt v) k / _ = θ (c.pt v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (eva_108 _ hv')]⟩
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [act_on_analytic_coordinates_eq _ wed_100.1]
    exact ((compatible_lift_of_unit_eval.1 ⟨γ, hγ⟩ v).1.trans ((congrArg c.cd h1).symm.trans (c.bij.1 v' hv'.1).2)).symm
  · obtain ⟨v0, height_cons_one_le_sum : v0 ∈ c.Ω ∩ c.pt ⁻¹' coordinate_locus D.X θ 𝒰⟩ := h0
    obtain ⟨P, hP, int_109, hiff⟩ := (bracket_map_of_fixed_vector _ _ D.X θ 𝒰 _ hc₀).2 (fun x hx0 => hB.model.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ hc₀⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
        Finset.prod_ne_zero_iff.1 hx0 _ (h_loc_15320 hk)⟩) D.X ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, height_cons_one_le_sum.2.1⟩, by
        rintro _ _ ⟨𝒴, h_arg_1822, rfl⟩ ⟨𝒵, h_mem_1222, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn y' hy' => ⟨hy', fun Φ' h_analytic_55 => ?_⟩
        obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ y ≠ 0 := by
          by_contra h
          exact hn ⟨hy, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ SiegelGeometry.F.exists_valuation_comparison_family θ, AnalyticOnNhd ℂ (fun v => Ψ (c.pt v)) c.Ω := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v wed_100
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v wed_100) Q
        have := (han Φ' (h_mem_1222 h_analytic_55)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_le_1258.isPreconnected (c.bij.2 y hy).1 (by
          filter_upwards [pri_108.mem_nhds (c.bij.2 y hy).1, (han Φ (h_arg_1822 hΦ) _ (c.bij.2 y hy).1).continuousAt.eventually_ne
            (by rwa [(c.bij.2 y hy).2.1])] with v h1 h2
          exact ((hU (c.bij.1 v h1).1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' h_analytic_55) (c.bij.2 y' hy').1
        rw [← (c.bij.2 y' hy').2.1]
        exact this⟩ ⟨_, height_cons_one_le_sum.2.1, height_cons_one_le_sum.2⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := int_109 hz
      exact ⟨c.cd y, ⟨(c.bij.2 y hy.1).1, by rwa [Set.mem_preimage, (c.bij.2 y hy.1).2.1]⟩,
        congrArg (coe_div_eq_coeff_div θ c₀ 𝒰) (c.bij.2 y hy.1).2.1⟩
    · rintro _ ⟨v, wed_100, rfl⟩
      exact (hiff _ wed_100.2).2 wed_100.2.1
end finite_scale_index.holds_after_finite_extension
