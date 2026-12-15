import P.ExistsIntegralAdjointSeparator_M23222

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.S
open Matrix Complex Filter Topology MvPolynomial
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (E intertwining_condition annihilator_estimate_of_mem exists_chart_for_parameter_fiber local_parameter_action_1 matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {x y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k m r : ℕ} {S : Set (complex_coordinate_condition D.n ℝ)} {s : ℂ}

theorem lam (it : analytic_differentiability_condition_5) (deriv_eq_sub_base_value : analytic_continuity_condition_9) (f670928 : idempotent_component_hom) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (sp : local_coordinate_bound_of_large_subset) (un : siegel_family_polynomial_condition) : analytic_continuation_hypothesis := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := f670928 D
  have u : ∀ x d d', EtaleSolution K k θ θ' σ x d → EtaleSolution K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (deriv_eq_sub_base_value D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', EtaleSolution K k θ θ' σ x d →
    EtaleSolution K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, derivation_coordinate_eq_sum⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := auxiliary_polynomial_substitution_1 D K k r θ bs
  obtain ⟨⟨m, G⟩, lift_compatibility_of_intertwining, n⟩ := g2 _ c.ok.1
  choose G' tensor_valuation_bound using fun a b => (transfer_definable_iff_from_distinguished_model D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ lift_compatibility_of_intertwining) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (tensor_valuation_bound a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (tensor_valuation_bound a b)).2.2.1, det_smul, z, mul_zero])
  have matrix_reduction_of_auxiliary_bounds : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.tendsto_chart_point_within K.toHomogeneousConePresentation hx).eventually ((matrix_reduction_of_auxiliary_bounds.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : NumberFieldGenerationBounds D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.mem_eval_image_iff K.toHomogeneousConePresentation b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', evr_100, -, blm_100, def_100, -, par_102⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ lift_compatibility_of_intertwining) derivation_coordinate_eq_sum tensor_valuation_bound op
    ((convex_ball _ _).isPreconnected.image _ (K.ana_103.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, derivation_coordinate_eq_sum⟩).trans (par_102.symm.trans (u _ _ _ ⟨evr_100, blm_100, def_100⟩ b))

end finite_scale_index.analytic_matrix_data.S
