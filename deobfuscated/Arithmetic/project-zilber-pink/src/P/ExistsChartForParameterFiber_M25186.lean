import P.ExistsValuationAdaptedCoordinates_M92156

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData point_set_condition bounded_root_coordinate_condition)
open Filter Topology Complex finite_scale_index.L
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {M p j : ℕ} {c y : complex_coordinate_condition D.n ℝ} {V : ValuationSubring ℂ} {ξ : complex_coordinate_condition D.n ℂ}

theorem negative_projector_identities (h : y ∈ D.X) : D.pm y * D.complex_structure_intertwine y = -I • D.pm y ∧ D.pm y * D.pm y = D.pm y := by
  have a : D.pm y * D.complex_structure_intertwine y = -I • D.pm y := by
    rw [IsHypersurfacePresentation.pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, ← sq, show D.complex_structure_intertwine y ^ (2 + 1) = -D.complex_structure_intertwine y from ad_cube_eq_neg (connectedComponentIn_subset _ _ h)]
    match_scalars <;> ring_nf
    simp; norm_num
  refine ⟨a, ?_⟩
  nth_rw 2 [IsHypersurfacePresentation.pm]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, sq, ← mul_assoc, a, smul_mul_assoc, a]
  match_scalars; ring_nf; simp
theorem differentiable_section_eval {f : T.R} (d : T.ideal_tuple_condition j f) : D.DifferentiablePointGerm fun y => T.ev (o.sec y) f :=
  let ⟨_, a, b⟩ := T.exists_finite_valuation_neighborhood f
  let ⟨M, M0, h⟩ := (o.op _).1 a
  ((o.exists_valuation_comparison_family M j _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ k e => b a (h a γ k e)⟩, by simp⟩).1.1
theorem deriv_eval_along_curve (u0 : threshold_subspace_1) (G : PairedRepresentationBounds m V p) {a I} (k : a ∈ m.χ) {γ : ℂ → T.X} (u : T.ev (γ 0) (transfer_derivation_bounds m a I) ≠ 0)
    (h : ∀ j f, T.ideal_tuple_condition j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (z : ∀ b, deriv (fun s => T.ev (γ s) (m.z (I b))) 0 = 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = 0 := by
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev (γ 0) : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g)]) (fun f g => by
      show deriv _ _ = T.ev (γ 0) f * deriv _ _ + T.ev (γ 0) g * deriv _ _
      simp only [map_mul, deriv_fun_mul (d f) (d g)]; ring)
    (fun a => show deriv _ _ = 0 by simp only [AlgHom.commutes, deriv_const]) z f
  exact (mul_eq_zero.1 z).resolve_left fun t => u (pow_eq_zero_iff'.1 ((map_pow (T.ev (γ 0)) _ N).symm.trans t)).1
theorem exists_veronese_factorization (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (is : Is o 1 C M m) {w} (a : D.PowerSeriesIntegralModel w) {γ : ℂ → T.X} (e : ∀ᶠ t in 𝓝 0, o.pr (γ t) = w t)
    (h : ∀ i, HasDerivAt (fun s => T.ev (γ s) (m.z i)) 0 0) (i) : deriv (fun t => D.co D.y₀ (w t) i) 0 = 0 := by
  obtain ⟨n, ε, v, -⟩ := is.exists_veronese_factorization
  have B := (C.base M M0 lie_word_functional_list).1
  obtain ⟨i₀, i0⟩ := ne_zero_of_order_eq_one m (γ 0)
  have d := fun k => (differentiable_at_of_chart (B.integral_of_derivation_valuation_bounds k).1 a.2.1 (orbit_mem_and_coordinates a)).hasDerivAt
  simp only [show ∀ y, trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y from fun y => (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y), Fin.prod_univ_succ] at v
  have z : C.θ M (w 0) (ε i₀ 0) ≠ 0 := let ⟨_, v⟩ := v (γ 0); e.self_of_nhds ▸ left_ne_zero_of_mul (right_ne_zero_of_mul (v i₀ ▸ i0))
  refine B.scalar_eq_zero_of_tangent_relation w a (deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 / C.θ M (w 0) (ε i₀ 0)) (fun k => ?_) i
  have q : (fun s => T.ev (γ s) (m.z i₀) * C.θ M (w s) k) =ᶠ[𝓝 0]
      fun s => T.ev (γ s) (m.z (ε.symm (Fin.cons k (Fin.tail (ε i₀))))) * C.θ M (w s) (ε i₀ 0) := e.mono fun s e => by
    obtain ⟨u, v⟩ := v (γ s)
    simp only [v, e, ε.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
  have q0 := q.self_of_nhds
  have := ((h i₀).fun_mul (d k)).unique (((h _).fun_mul (d _)).congr_of_eventuallyEq q)
  rw [div_mul_eq_mul_div, eq_div_iff z]
  refine mul_left_cancel₀ i0 ?_
  linear_combination C.θ M (w 0) (ε i₀ 0) * this - deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 * q0
variable (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)
include ch weighted_projectors_mul_inverse
theorem coordinate_exp_automorphism (h : y ∈ D.X) (k : c ∈ D.X) : N.ProductFieldAutomorphism D (D.e2 (D.co y c)) := (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ h).2.1 _ (((ch D).1 _ h).2 c k).1)
theorem exists_chart_for_parameter_fiber (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) {y₁ y₂} (h₁ : y₁ ∈ D.X) (h₂ : y₂ ∈ D.X) (h : c ∈ D.X) : ∃ Ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ, ∀ᶠ ξ in 𝓝 (D.co y₁ c),
    DifferentiableAt ℂ Ψ ξ ∧ ∀ x ∈ D.X, D.co y₁ x = ξ → D.co y₂ x = Ψ ξ := by
  have k := ((ch D).1 _ h₁).2
  have u := fun x => coordinate_exp_automorphism ch weighted_projectors_mul_inverse (c := x) h₁
  obtain ⟨Φ, ana_103, -, ev⟩ := permuted_coordinate_valuation_gap D _ h₂ _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := SurjectiveParabolicLieEndomorphism.exi_104 (u _ h).2 i
  generalize (D.e2 (D.co y₁ c))⁻¹ = B at i i'
  have d : Differentiable ℂ fun ξ i j => (D.e2 ξ * B) i j := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
    simp only [IsHypersurfacePresentation.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine ⟨Φ ∘ fun ξ i j => (D.e2 ξ * B) i j, ((d.continuous.tendsto _).eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i)
    (ana_103.eventually_analyticAt.and (ev _ self_mem_nhdsWithin)))).mono fun ξ e => ⟨e.1.differentiableAt.comp ξ (d ξ), ?_⟩⟩
  rintro x b rfl
  have g : N.ProductFieldAutomorphism D (D.e2 (D.co y₁ x) * B) := ⟨det_mul _ B ▸ (u _ b).1.mul (isUnit_det_of_left_inverse i), SurjectiveParabolicLieEndomorphism.mul (u _ b).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e.2 g
  exact (congrArg _ ((((weighted_projectors_mul_inverse D).2.2 _ h).2.2.2 _ y g e1).1 x (((((weighted_projectors_mul_inverse D).2.2 _ h₁).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ b).2.1)))).trans e2
theorem exists_branched_fibers_and_pullback (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (h : c ∈ D.X) : ∃ Λ : complex_coordinate_condition D.n ℂ →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ ξ, D.pm c *ᵥ ξ = ξ → ξ ≠ 0 → Λ ξ ≠ 0 ∧ ∃ (r : ℂ) (w : _), r ≠ 0 ∧ D.PowerSeriesIntegralModel w ∧
    w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, D.co c (w t) = (t * r) • ξ) ∧ HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have c0 : D.co c c = 0 := by simp [IsHypersurfacePresentation.co, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mul_vec_self_1]
  obtain ⟨Ψ, a⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap h m0 h
  obtain ⟨h_loc_7724, a'⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap m0 h h
  have k := ((ch D).1 _ h).2
  have n := (k c h).2.2.2 _ self_mem_nhdsWithin
  rw [c0] at a n
  refine ⟨fderiv ℂ Ψ 0, fun ξ e z => ?_⟩
  have l : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ ξ)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, b⟩ := Metric.eventually_nhds_iff_ball.1 ((l.eventually a).and ((tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun t =>
    show D.pm c *ᵥ t • ξ = t • ξ by rw [mulVec_smul, e]⟩).eventually n))
  replace b := fun t (u : t ∈ Metric.ball (0 : ℂ) 1) => b (t * r) (by simpa [abs_of_pos tendsto_inv_pow_at_top_zero, tendsto_inv_pow_at_top_zero] using u)
  choose! w tez_100 twm_100 using fun t u => (b t u).2
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have r1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 tendsto_inv_pow_at_top_zero.ne'
  have wei_121 : w 0 = c := (((weighted_projectors_mul_inverse D).2.2 _ h).2.2.2 _ c (coordinate_exp_automorphism ch weighted_projectors_mul_inverse h h) (k c h).2.1).1 _ (by
    rw [c0.trans ((twm_100 0 o).trans (by simp)).symm]; exact (k _ (tez_100 0 o)).2.1)
  have s : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (t * r) • ξ) ((r : ℂ) • ξ) t := fun t => (hasDerivAt_mul_const (r : ℂ)).smul_const ξ
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (w t) = Ψ ((t * r) • ξ) := fun t u => (b t u).1.2 _ (tez_100 t u) (twm_100 t u)
  have d : HasDerivAt (fun t => D.co D.y₀ (w t)) ((r : ℂ) • fderiv ℂ Ψ 0 ξ) 0 := by
    simpa using ((b 0 o).1.1.hasFDerivAt.comp_hasDerivAt 0 (s 0)).congr_of_eventuallyEq (mem_of_superset B q)
  refine ⟨fun t => smul_ne_zero r1 z ?_, r, w, r1, ⟨differentiableOn_pi.1 fun t u =>
    (((b t u).1.1.comp t (s t).differentiableAt).differentiableWithinAt).congr q (q t u), tez_100, 1 / 2, by norm_num, fun t =>
    smul_ne_zero (mul_ne_zero (by norm_num) r1) z ((twm_100 (1 / 2) (by norm_num)).symm.trans (by rw [t, wei_121, c0]))⟩, wei_121, twm_100, d⟩
  rw [← wei_121] at a'
  refine ((s 0).unique ((a'.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq ?_)).trans (by simp [t])
  filter_upwards [d.continuousAt.tendsto.eventually a', B] with t u v
  exact (twm_100 t v).symm.trans (wei_121 ▸ u.2 _ (tez_100 t v) rfl)

theorem submodule_of_weight_valuation (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (admissible_weight_of_valuation : admissible_weight.polynomial_valuation_condition_12) (u0 : threshold_subspace_1) : field_valuation_extension_condition_1 := by
  intro D C M T o m M0 lie_word_functional_list is c 𝔱 definable_vector_combination a k J u
  have h := definable_vector_combination.1.1
  obtain ⟨p, V, G, -⟩ := exists_common_valuation (admissible_weight_of_valuation T m o.can.1) (admissible_weight_of_valuation T m o.can.1)
  obtain ⟨Λ, hΛ⟩ := exists_branched_fibers_and_pullback ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap h
  choose φ h_loc_3617 h_mem_2215 using fun i => differentiable_section_eval (o := o) (m.map_zeta_ratio_inv_action i)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨d, hd⟩ : ∃ d : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin (T.n + 1) → ℂ, ∀ w (r : ℂ) ξ, D.PowerSeriesIntegralModel w → w 0 = c → HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 →
      ∀ b, HasDerivAt (fun t => T.ev (o.sec (w t)) (m.z (J b))) (r * d ξ b) 0 :=
    ⟨LinearMap.pi fun b => (fderivWithin ℂ (φ (J b)) (D.co D.y₀ '' D.X) (D.co D.y₀ c)).toLinearMap ∘ₗ Λ.toLinearMap, by
      rintro w r ξ a rfl e b
      simpa using (((h_loc_3617 (J b) _ ⟨_, h, rfl⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0 (e.hasDerivWithinAt (s := Metric.ball 0 1)) fun t u =>
        Set.mem_image_of_mem _ (a.2.1 t u)).hasDerivAt B).congr_of_eventuallyEq (mem_of_superset B fun t u => h_mem_2215 _ _ (a.2.1 t u))⟩
  have pp : ∀ η, D.pm c *ᵥ D.pm c *ᵥ η = D.pm c *ᵥ η := fun η => by rw [mulVec_mulVec, (negative_projector_identities h).2]
  generalize hW : Submodule.span ℂ (⋃ U, ⋃ _ : root_coroot_compatibility c 𝔱 U, BoundedLatticePairs c o m J U) = W
  have singleton_height_bound_iff : ∀ U, root_coroot_compatibility c 𝔱 U → ∀ ξ ∈ BoundedLatticePairs c o m J U, ξ ∈ W := fun U k ξ e => hW ▸ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨U, k, e⟩)
  have polynomial_differentiation_condition_1 : ∀ x, d (D.pm c *ᵥ block_mem_lie_algebra_iff (ad D.L ℝ c *ᵥ x)) ∈ W := fun x => definable_vector_combination.2.2.trans (iSup₂_le (a := (W.restrictScalars ℝ).comap
      ((d ∘ₗ (D.pm c).mulVecLin).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _)) fun U k x b => show d (D.pm c *ᵥ block_mem_lie_algebra_iff x) ∈ W by
    by_cases z : D.pm c *ᵥ block_mem_lie_algebra_iff x = 0
    · rw [z, map_zero]; exact zero_mem _
    obtain ⟨-, r, w, tendsto_inv_pow_at_top_zero, a, wei_121, e, e'⟩ := hΛ _ (pp _) z
    have s : ∀ x ∈ derivation_residue_set U, block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral U := fun x m => mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
    have n := ad_mem_of_mem_derivation_residue k.1.1.2.2
    refine (W.smul_mem_iff tendsto_inv_pow_at_top_zero).1 (singleton_height_bound_iff U k _ (.inr ⟨w, a, wei_121, fun t v => ((count_le_succ_height_mul_pi D U c k.1.1).2.2.2.2.2.1 _ (a.2.1 t v)).2
      (e t v ▸ Submodule.smul_mem _ _ ⟨?_, _, rfl⟩), funext fun b => (hd w r _ a wei_121 e' b).deriv.symm⟩))
    simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_complexification, ← complexify_mul_vec_1]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (s _ (n _ b))) (s _ (n _ (n _ b))))) ⟨x, rfl⟩
  have mul_le_small_rpow : ∀ y ∈ D.X, D.lie_subspace_compatible ⊤ y := fun y h => ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  let E := (LinearMap.toSpanSingleton ℂ _ fun b => T.ev (o.sec c) (m.z (J b))).coprod (d ∘ₗ (D.slice ⊤ c).subtype)
  have : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, (count_le_succ_height_mul_pi D ⊤ c (mul_le_small_rpow c h)).2.2.2.2.2.2.1, ((polynomial_continuity_2 D ⊤ _ (mul_le_small_rpow _ (mem_connectedComponentIn D.mem))).1 c ⟨h, mem_derivation_residue_set_top⟩).2, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound,
      show derivation_residue_set ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_derivation_residue_set_top, top_inf_eq, Module.finrank_self, Module.finrank_fin_fun, add_comm, o.can.2]; rfl)).1
    ((injective_iff_map_eq_zero E).2 (by
      rintro ⟨s, _, q, η, rfl⟩ e
      replace e : ∀ b, s * T.ev (o.sec c) (m.z (J b)) + d (D.pm c *ᵥ η) b = 0 := congrFun e
      have z : D.pm c *ᵥ η = 0 := by_contra fun z => by
        obtain ⟨n, r, w, tendsto_inv_pow_at_top_zero, a, rfl, -, e'⟩ := hΛ _ (pp _) z
        have x := (hasDerivAt_mul_const (x := 0) (r * s)).cexp
        have dg : ∀ j f, T.ideal_tuple_condition j f → DifferentiableAt ℂ (fun t => T.ev (Units.mk0 _ (exp_ne_zero (t * (r * s))) • o.sec (w t)) f) 0 := fun j f g => by
          simp only [show ∀ s y, T.ev (s • y) f = _ from g]
          exact (x.differentiableAt.fun_pow j).fun_mul (differentiable_at_of_chart (differentiable_section_eval g) a.2.1 (orbit_mem_and_coordinates a))
        have := deriv_eval_along_curve u0 G k (I := J) (by simpa using u) dg fun b => by
          simp only [eval_chart_coordinate]
          exact (x.fun_mul (hd w r _ a rfl e' b)).deriv.trans (by simp; linear_combination r * e b)
        exact smul_ne_zero tendsto_inv_pow_at_top_zero n (funext fun i => (hasDerivAt_pi.1 e' i).deriv.symm.trans (exists_veronese_factorization M0 lie_word_functional_list is a
          (mem_of_superset B fun t v => (projection_smul_2 _ _).trans (o.sc _ (a.2.1 t v)).1) (fun i => this _ ▸ (dg 1 _ (m.map_zeta_ratio_inv_action i)).hasDerivAt) i))
      refine Prod.ext ((mul_eq_zero.1 (by simpa [z] using e 0)).resolve_right fun t => u (by simp [transfer_derivation_bounds, t])) (Subtype.ext z)))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨⟨s, _, q, η, rfl⟩, rfl⟩ := this v
  refine add_mem (W.smul_mem s (singleton_height_bound_iff ⊥ ⟨⟨⟨h, fun _ _ _ b => ?_, fun _ b => ?_⟩, fun _ _ _ => bot_le⟩, fun _ _ _ b => ?_, by simp, fun _ b _ => b⟩ _
    (.inl rfl))) (show d (D.pm c *ᵥ η) ∈ W from ?_)
  · rw [b, mulVec_zero]; exact zero_mem _
  · rw [b, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
  · rw [b, mulVec_zero]; exact zero_mem _
  simp only [complexify_mul_vec_1, ← ad_complexification, mulVec_mulVec, show D.pm c * ad D.L ℂ (block_mem_lie_algebra_iff c) = _ from (negative_projector_identities h).1, smul_mulVec, map_smul,
    W.smul_mem_iff (neg_ne_zero.2 I_ne_zero)] at polynomial_differentiation_condition_1
  rw [show η = block_mem_lie_algebra_iff (re ∘ η) + I • block_mem_lie_algebra_iff (im ∘ η) from funext fun i => (re_add_im (η i)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add,
    mulVec_smul, map_add, map_smul]
  exact add_mem (polynomial_differentiation_condition_1 _) (W.smul_mem _ (polynomial_differentiation_condition_1 _))

end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
