import P.TrdegOfIndependentCoordinatePolynomial_M26805
import P.ExistsNonzeroMinorAndLargerVanish_M24906
import P.HomogeneousIdealVanishesSmul_M92753

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ContinuousAnalyticMaps
open Matrix Complex Filter Topology Set MatrixEvaluation
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients intertwining_condition)
open SiegelGeometry (HomogeneousEliminationData)
open MvPolynomial (eval)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {k r j : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f : differential_generation_condition D} {p q : complex_coordinate_condition D.n ℝ} {O U : Set (complex_coordinate_condition D.n ℝ)}
  {ι : Type} {𝓕 : Filter ι} {F : ι → differential_generation_condition D}

theorem automorphism_eval_tendsto (z : ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => σ z) galois_valuation_estimate (𝓝 z) := by
  exact tendsto_inf_right (tendsto_iInf' z tendsto_comap)
theorem analytic_det_and_inverse_entries (M : transform_compatible r ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => M.map σ) galois_valuation_estimate (𝓝 M) := by
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => automorphism_eval_tendsto _
theorem norm_leading_coeff_mul_le {q : Polynomial ℂ} (m : q.Monic) {z : ℂ} (h : q.IsRoot z) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ i < q.natDegree, ‖q.coeff i‖ ≤ C) :
    ‖z‖ ≤ C + 1 := by
  lift C to NNReal using c0
  have := h.norm_lt_cauchyBound m.ne_zero
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  exact_mod_cast this.le.trans (add_le_add (Finset.sup_le (a := C) fun i k => b i (Finset.mem_range.1 k)) le_rfl)
theorem tendsto_diagonal_of_uniform (h : TendstoUniformlyOn F f 𝓕 O) (o : O ∈ 𝓝[D.X] q) (c : ContinuousWithinAt f D.X q) {κ : Type} {𝓖 : Filter κ}
    {a : κ → ι} {x : κ → complex_coordinate_condition D.n ℝ} (ha : Tendsto a 𝓖 𝓕) (hx : Tendsto x 𝓖 (𝓝[D.X] q)) :
    Tendsto (fun t => F (a t) (x t)) 𝓖 (𝓝 (f q)) := by
  exact TendstoUniformlyOn.tendsto_comp (F := fun t => F (a t)) (s := O ∩ D.X)
    (fun u hu => ha.eventually (h.mono inter_subset_left u hu)) (c.mono inter_subset_right)
    ((nhdsWithin_inter_of_mem o).symm ▸ hx)
theorem analytic_at_chart_pullback {v} (wed_100 : v ∈ K.Ω) (h : analytic_at_point D f (K.pt v)) : AnalyticAt ℂ (fun v => f (K.pt v)) v := by
  have := (Ab.analytic_iff_analytic_at_chart K.toHomogeneousConePresentation (K.bij.1 v wed_100).1).1 h
  rwa [(K.bij.1 v wed_100).2] at this
theorem uniform_limit_local_bound (filtered_prime_power_condition : locally_uniform_convergence_of_uniform_on_nhd) (K : ScaledLaurentMonomialData D) (o : NumberFieldGenerationBounds D U) (u : IsPreconnected U) (h : ∀ x ∈ U, analytic_at_point D f x) {C : ℝ}
    (b : ∀ᶠ i in 𝓕, ∀ x ∈ U, analytic_at_point D (F i) x ∧ ‖F i x‖ ≤ C) (hp : p ∈ U) (m : O ∈ 𝓝[D.X] p) (t : TendstoUniformlyOn F f 𝓕 O)
    (hq : q ∈ U) {x : ι → complex_coordinate_condition D.n ℝ} (hx : Tendsto x 𝓕 (𝓝[D.X] q)) : Tendsto (fun i => F i (x i)) 𝓕 (𝓝 (f q)) := by
  have e : K.cd '' U = K.Ω ∩ K.pt ⁻¹' U := Subset.antisymm (image_subset_iff.2 fun y a => ⟨(K.bij.2 y (o y a).1).1,
    show K.pt _ ∈ U by rwa [(K.bij.2 y (o y a).1).2.1]⟩) fun v a => ⟨_, a.2, (K.bij.1 v a.1).2⟩
  have op : IsOpen (K.cd '' U) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y a => e.symm ▸ inter_mem
    (K.op.1.mem_nhds (K.bij.2 y (o y a).1).1) (Ab.tendsto_chart_point_within K.toHomogeneousConePresentation (o y a).1 (o y a).2))
  have ana_103 : ∀ g : differential_generation_condition D, (∀ x ∈ U, analytic_at_point D g x) → AnalyticOnNhd ℂ (fun v => g (K.pt v)) (K.cd '' U) := fun g a v m =>
    analytic_at_chart_pullback (e.le m).1 (a _ (e.le m).2)
  have := (filtered_prime_power_condition _ _ 𝓕 _ (fun i v => F i (K.pt v)) _ C op (u.image _ (K.ana_103.2.mono fun y a => (o y a).1)) (ana_103 f h)
    (b.mono fun i a => ⟨ana_103 _ fun y m => (a y m).1, fun v m => (a _ (e.le m).2).2⟩) _ ⟨p, hp, rfl⟩ _
    (Ab.tendsto_chart_point_within K.toHomogeneousConePresentation (o p hp).1 m) (t.comp _)).tendsto_comp (ana_103 f h _ ⟨q, hq, rfl⟩).continuousAt.continuousWithinAt ⟨q, hq, rfl⟩
    (g := fun i => K.cd (x i)) (op.nhdsWithin_eq ⟨q, hq, rfl⟩ ▸ (K.ana_103.2 q (o q hq).1).tendsto.comp hx)
  rw [(K.bij.2 q (o q hq).1).2.1] at this
  exact this.congr' ((hx.eventually self_mem_nhdsWithin).mono fun i a => congrArg _ (K.bij.2 _ a).2.1)
theorem commuting_span_involution_bound (h : ∀ x ∈ D.X, analytic_at_point D f x) (b : ∀ᶠ i in 𝓕, ∀ x ∈ O, analytic_at_point D (F i) x) (t : TendstoUniformlyOn F f 𝓕 O) :
    IterateGrowthBounds 𝓕 (Metric.ball 1 1 ×ˢ (K.Ω ∩ K.pt ⁻¹' O)) (fun i => K.hat 1 (F i)) (K.hat 1 f) := by
  have ana_103 : ∀ (g : differential_generation_condition D) (a : ℂ × _), a.2 ∈ K.Ω → analytic_at_point D g (K.pt a.2) → AnalyticAt ℂ (K.hat 1 g) a := fun g a m o =>
    (analyticAt_fst.pow 1).mul ((analytic_at_chart_pullback m o).comp analyticAt_snd)
  refine ⟨fun a m => ana_103 _ a m.2.1 (h _ (K.bij.1 _ m.2.1).1), b.mono fun i e a m => ana_103 _ a m.2.1 (e _ m.2.2),
    Metric.tendstoUniformlyOn_iff.2 fun ε e => (Metric.tendstoUniformlyOn_iff.1 t _ (half_pos e)).mono fun i s a m => ?_⟩
  have a1 := norm_lt_of_mem_ball m.1
  have a2 := s _ m.2.2
  rw [dist_eq_norm] at a2
  rw [norm_one] at a1
  rw [dist_eq_norm, ScaledLaurentMonomialData.hat, ScaledLaurentMonomialData.hat, ← mul_sub, norm_mul, pow_one]
  exact (mul_lt_mul'' a1 a2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
theorem iterate_growth_bounds_of_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {O : Set E} {Φ' : ι → E → Fin r → ℂ} {Φ : E → Fin r → ℂ}
    (h : ∀ a, IterateGrowthBounds 𝓕 O (fun i x => Φ' i x a) fun x => Φ x a) : IterateGrowthBounds 𝓕 O Φ' Φ := by
  exact ⟨fun x m => analyticAt_pi_iff.2 fun a => (h a).1 x m, (eventually_all.2 fun a => (h a).2.1).mono fun i e x m =>
    analyticAt_pi_iff.2 fun a => e a x m, Metric.tendstoUniformlyOn_iff.2 fun ε e => (eventually_all.2 fun a =>
      Metric.tendstoUniformlyOn_iff.1 (h a).2.2 ε e).mono fun i s x m => (dist_pi_lt_iff e).2 fun a => s a x m⟩
def rational_matrix_point_condition (c : (ℂ ≃+* ℂ) → RationalAndLocalMatrixData D) (q : complex_coordinate_condition D.n ℝ) : Prop :=
  (∀ᶠ σ in galois_valuation_estimate, (c σ).σ = σ ∧ (c σ).y = q ∧ (c σ).y' = q ∧ (c σ).s = 1) ∧ Tendsto (fun σ => (c σ).h) galois_valuation_estimate (𝓝 1)

variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (jacobian_matrix_identity : analytic_continuity_condition_9) (it : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (bounded_aeval_int : adjoint_dilate_cover) (blm_100 : analytic_polynomial_hypothesis_8) (B : AnalyticParametrization 3 k θ)
include jacobian_matrix_identity
theorem mab_100 (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (K : ScaledLaurentMonomialData D) (hp : p ∈ D.X) (a : ∀ i, IsAlgebraic ℚ (p i)) (hq : q ∈ D.X) : ∃ c, rational_matrix_point_condition c q := by
  obtain ⟨t, t', -⟩ := ((ch D).1 p hp).2 q hq
  replace t := (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 p hp).2.1 _ t)
  have c : ∀ σ : ℂ ≃+* ℂ, (∀ z, IsAlgebraic ℚ z → σ z = z) → ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.h = 1 := fun σ h =>
    ⟨⟨σ, p, p, 1, 1, hp, hp, ⟨by simp, by simp⟩, one_ne_zero, by
      have i := h I ⟨.X ^ 2 + 1, (Polynomial.monic_X_pow_add (by simp)).ne_zero, by simp⟩
      have y : ∀ l, σ (p l) = p l := fun l => h _ (a l).algebraMap
      rw [show (D.exi_101 p).map σ = D.exi_101 p from Matrix.ext fun _ _ => by
        simp [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, ad, block_mem_lie_algebra_iff, sq, mul_apply, Matrix.sum_apply, i, y, map_ofNat], mul_one, one_mul, analytic_on_complex_ball.P.projection_projection_eq_inter hp]⟩,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -⟩ := (jacobian_matrix_identity D K (c (.refl ℂ) fun _ _ => rfl).choose).2.2.2.2.2.2.2.2.2 _ t p hp q t'
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, -⟩ := (jacobian_matrix_identity D K m).2.2.2.2.2.2.1
  have : Nonempty (RationalAndLocalMatrixData D) := ⟨m⟩
  choose! e he using fun (σ : ℂ ≃+* ℂ) (h : ∀ z, IsAlgebraic ℚ z → σ z = z) => show ∃ e : RationalAndLocalMatrixData D,
      (e.σ = σ ∧ e.y = q ∧ e.y' = q ∧ e.s = 1) ∧ m.h * m.h⁻¹.map σ = e.h by
    obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := c σ h
    obtain ⟨d, d1, d2, d3, analytic_complexity_bound, -⟩ := (jacobian_matrix_identity D K l).2.2.2.2.2.2.2.1 c (by rw [c2, exi_119, dot_product_singleton_words])
    obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul, -⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.1 m (by rw [dot_product_singleton_words, d3, curve_point_vanishing_of_fiber_hypotheses])
    obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, -⟩ := (jacobian_matrix_identity D K a).2.2.2.2.2.1 _ (inv_ne_zero a.ok.2.2.2.1)
    exact ⟨e, ⟨by rw [e1, a1, d1, l1, m1, c1]; rfl, by rw [e2, a2, d2, exists_square_decomposition_of_quartic, ad_cube_apply_eq_ad_apply], by rw [spe_100, a3, ad_cube_apply_eq_ad_apply],
      integral_polynomial_hypothesis_of_aux_conditions.trans (mul_inv_cancel₀ a.ok.2.2.2.1)⟩, by rw [finite_prime_condition_of_max_valuation_diff, le_one_sub_inv_mul, analytic_complexity_bound, exists_affine_fourth_power_repr, integer_ring_criterion_of_saturation, c1, m1, one_mul]; rfl⟩
  have g : ∀ᶠ σ in galois_valuation_estimate, ∀ z, IsAlgebraic ℚ z → σ z = z := mem_inf_of_left (mem_principal_self _)
  exact ⟨e, g.mono fun σ h => (he σ h).1, mul_nonsing_inv _ m.ok.2.2.1.1 ▸
    ((analytic_det_and_inverse_entries _).const_mul m.h).congr' (g.mono fun σ h => (he σ h).2)⟩
include B
include rk in
theorem exists_uniform_lattice_bound_1 (h : FinitelyGeneratedRelAlgClosedBase D (k * j) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ σ in galois_valuation_estimate, ∀ x d θ' f', EtaleSolution K k θ θ' σ x d → K.J d (k * j) f f' →
    ‖f' x‖ ≤ C * ‖θ' x‖ ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, local_congruence_of_intertwining, e⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ exists_bounded_polynomial_coefficients
  replace e := fun s x hx => ((e s x hx).2 ()).1
  replace local_congruence_of_intertwining := local_congruence_of_intertwining ()
  generalize R () = R at e local_congruence_of_intertwining
  refine ⟨∑ i ∈ Finset.range R.natDegree, ∑ m ∈ (R.coeff i).support, ‖(R.coeff i).coeff m‖ + 1 + 1, by positivity,
    ((tendsto_finsetSum (Finset.range R.natDegree) fun i _ => tendsto_finsetSum (R.coeff i).support fun m _ =>
      (automorphism_eval_tendsto ((R.coeff i).coeff m)).norm).eventually_le_const (lt_add_one _)).mono ?_⟩
  rintro _ le _ d θ' f' ⟨rfl, rfl, u⟩ v
  obtain ⟨_, b, -⟩ := B.1
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  have a := fun i => ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (u i)).2.2.1
  have n : 0 < ‖θ' d.y'‖ := norm_pos_iff.2 fun z => b.model.ne _ d.ok.1 (funext fun i => (map_eq_zero d.σ).1
    ((a i).trans (mul_eq_zero_of_right _ (congrFun z i))))
  obtain ⟨t, ht⟩ := d.σ.surjective ((‖θ' d.y'‖⁻¹ : ℝ) / d.s ^ k)
  have := norm_leading_coeff_mul_le ((local_congruence_of_intertwining.map _).map (d.σ : ℂ →+* ℂ)) (Polynomial.IsRoot.map (e t _ d.ok.1)) (le_trans (by positivity) le) fun i hi => by
    rw [(local_congruence_of_intertwining.map _).natDegree_map, local_congruence_of_intertwining.natDegree_map] at hi
    rw [Polynomial.coeff_map, Polynomial.coeff_map, MvPolynomial.eval_eq, map_sum]
    refine ((norm_sum_le_of_le _ fun m _ => ?_).trans (Finset.single_le_sum (f := fun i => ∑ m ∈ (R.coeff i).support,
      ‖d.σ ((R.coeff i).coeff m)‖) (fun _ _ => by positivity) (Finset.mem_range.2 hi))).trans le
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_)
    rw [map_pow, norm_pow, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, ht, a, ← mul_assoc, div_mul_cancel₀ _ s0,
      norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) ((inv_mul_le_one₀ n).2 (norm_le_pi_norm _ l))
  rwa [map_mul, map_pow, RingHom.coe_coe, ht, ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ v).2.2.1, pow_mul, ← mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ s0, norm_mul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow,
    inv_mul_le_iff₀' (pow_pos n j)] at this
include it
theorem exists_invertible_matrix_of_embeddings (exists_unique_adic_variable_lift : differential_measure_bound_by_function) (mt : analytic_polynomial_extension_property_1) (hq : q ∈ D.X) (o : O ∈ 𝓝[D.X] q) {φ ψ : (ℂ ≃+* ℂ) → complex_coordinate_condition D.n ℝ → Fin r → ℂ}
    (t : ∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) galois_valuation_estimate O ∧ TendstoUniformlyOn (fun σ x => ψ σ x i) (θ · i) galois_valuation_estimate O)
    (g : ∀ᶠ σ in galois_valuation_estimate, AffineRelationSystem K k θ (φ σ) O σ ∧ AffineRelationSystem K k θ (ψ σ) O σ) :
    (∃ x, Tendsto x galois_valuation_estimate (𝓝[D.X] q) ∧ ∀ᶠ σ in galois_valuation_estimate, HomogeneousEliminationData (φ σ (x σ)) (ψ σ q)) ∧
      ∃ O' ∈ 𝓝[D.X] q, ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ O', ∀ x' ∈ O', HomogeneousEliminationData (φ σ x) (φ σ x') → x = x' := by
  obtain ⟨I, inj, e⟩ := exists_unique_adic_variable_lift D K k r θ B q hq
  have h := fun i => (it D _).1.1 (B.2.2.1 i).1.1
  have c1 := fun i => commuting_span_involution_bound (K := K) (h i) (g.mono fun σ a => a.1.integral_of_derivation_valuation_bounds jacobian_matrix_identity i) (t i).1
  have c2 := fun i => commuting_span_involution_bound (K := K) (h i) (g.mono fun σ a => a.2.integral_of_derivation_valuation_bounds jacobian_matrix_identity i) (t i).2
  have pc := fun x m => (K.bij.2 x m).2.1
  have scaled_matrix_product_expansion := (K.ana_103.2 q hq).tendsto
  obtain ⟨⟨O', o', weighted_polynomial_degree⟩, m⟩ := mt _ _ _ galois_valuation_estimate _ _ (prod_mem_nhds (Metric.ball_mem_nhds 1 one_pos) (inter_mem (K.op.1.mem_nhds
    (K.bij.2 q hq).1) (Ab.tendsto_chart_point_within K.toHomogeneousConePresentation hq o))) _ _ (by simp [add_comm]) inj (iterate_growth_bounds_of_pointwise fun a => c1 (I a))
  obtain ⟨x, x1, -, deformed_anticommutator⟩ := m _ (iterate_growth_bounds_of_pointwise fun a => c2 (I a))
  refine ⟨⟨_, (Ab.tendsto_chart_point_within K.toHomogeneousConePresentation hq).comp x1.snd_nhds, ((x1.fst_nhds.eventually_ne one_ne_zero).and (eventually_all.2 fun i =>
    show ∀ᶠ σ in galois_valuation_estimate, K.hat 1 (φ σ · i) (x σ) = K.hat 1 (ψ σ · i) (1, K.cd q) from ?_)).mono fun σ a =>
      ⟨_, a.1, funext fun i => by simpa [ScaledLaurentMonomialData.hat, pc q hq] using (a.2 i).symm⟩⟩, ?_⟩
  · obtain ⟨j, P, p1, p2, y, hy, projection_eq_of_bracket_eq_zero⟩ := e i
    have w : ∀ (χ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) a, (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l => K.hat 1 (χ · (I l)) a) =
        a.1 ^ 1 • fun b => χ (K.pt a.2) (b.elim i I) := fun χ a => funext fun b => by cases b <;> rfl
    have z : ∀ σ χ a, AffineRelationSystem K k θ χ O σ → K.pt a.2 ∈ O → eval (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l =>
        K.hat 1 (χ · (I l)) a) (P.map (σ : ℂ →+* ℂ)) = 0 := fun σ χ a u m => by
      obtain ⟨d, rfl, v, v'⟩ := u _ m
      have := ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ ((jacobian_matrix_identity D K d).2.2.2.2.1 _ _ _ (fun y b => θ y (b.elim i I)) (fun y b => χ y (b.elim i I)) P
        (fun b => v' _) p1)).2.2.1
      simp only [p2 _ d.ok.1, map_zero, v] at this
      rw [w, is_admissible_matrix.holds_for_admissible_forms.homogeneous_ideal_vanishes_smul (p1.map _), (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ d.ok.2.2.2.1), mul_zero]
    refine deformed_anticommutator _ _ _ P (fun σ => P.map (σ : ℂ →+* ℂ)) (c1 i) (c2 i) (fun σ => MvPolynomial.support_map_subset _ _)
      (fun m => by simp only [MvPolynomial.coeff_map]; exact automorphism_eval_tendsto _)
      (g.mono fun σ a b m => ⟨z σ _ b a.1 m.2.2, z σ _ b a.2 m.2.2⟩) fun n => projection_eq_of_bracket_eq_zero ?_
    generalize MvPolynomial.pderiv none P = Q at n
    have mm : (fun y => eval (fun b => θ y (b.elim i I)) Q) ∈ intertwining_condition D := by
      clear n
      induction Q using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.eval_C]; exact (intertwining_condition D).algebraMap_mem a
      | add a b u v => simp only [map_add]; exact add_mem u v
      | mul_X a b u => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem u (B.2.2.1 (b.elim i I)).1
    exact (it D _).2.2 0 _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 mm.1 x m, 0, analyticAt_const,
      .of_forall fun _ => rfl⟩) q hq ((((tendsto_const_nhds.prodMk_nhds scaled_matrix_product_expansion).eventually n).and self_mem_nhdsWithin).mono
        fun x a => by simpa [w, pc x a.2] using a.1) hy
  obtain ⟨_, b, -⟩ := B.1
  obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hq)
  have s1 : Tendsto (fun a => a.2.1) (galois_valuation_estimate ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_fst.comp tendsto_snd
  have s2 : Tendsto (fun a => a.2.2) (galois_valuation_estimate ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_snd.comp tendsto_snd
  have derivation_coordinate_eq_sum := tendsto_diagonal_of_uniform (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s1
  have deriv_eq_sub_base_value := (tendsto_diagonal_of_uniform (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s2).div derivation_coordinate_eq_sum n
  rw [div_self n] at deriv_eq_sub_base_value
  obtain ⟨_, u1, _, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := eventually_prod_iff.1 ((derivation_coordinate_eq_sum.eventually_ne n).and (((deriv_eq_sub_base_value.prodMk_nhds (scaled_matrix_product_expansion.comp s1)).eventually o').and
    ((tendsto_const_nhds.prodMk_nhds (scaled_matrix_product_expansion.comp s2)).eventually o')))
  obtain ⟨W, tez_100, twm_100⟩ := mem_prod_self_iff.1 mem_subfield_of_algebraic_sequence
  refine ⟨_, inter_mem tez_100 self_mem_nhdsWithin, (u1.and weighted_polynomial_degree).mono fun σ a x m x' m' ⟨s, _, e⟩ => ?_⟩
  obtain ⟨v1, v2, v3⟩ := triple_sub_one_mul_eq_zero a.1 (twm_100 (mk_mem_prod m.1 m'.1))
  rw [← pc x m.2, ← pc x' m'.2]
  exact congrArg (K.pt ·.2) (a.2 v2 v3 (funext fun l => by
    simp [ScaledLaurentMonomialData.hat, pc x m.2, pc x' m'.2, e, mul_div_cancel_right₀ s v1]))
include cn bounded_aeval_int blm_100
theorem exists_column_choice_for_det_product (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (sp : local_coordinate_bound_of_large_subset) (hq : q ∈ D.X) {c} (h : rational_matrix_point_condition c q) : ∃ (ρ C : ℝ) (m : ℕ) (G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ)
    (φ : (ℂ ≃+* ℂ) → complex_coordinate_condition D.n ℝ → Fin r → ℂ) (G' : (ℂ ≃+* ℂ) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ), D.n < ρ ∧
    (∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) galois_valuation_estimate (block_diagonal_adjoint D q ρ)) ∧ (∀ y ∈ block_diagonal_adjoint D q ρ, (G y).det ≠ 0 ∧
      ∀ x, Tendsto x galois_valuation_estimate (𝓝[D.X] y) → Tendsto (fun σ => G' σ (x σ)) galois_valuation_estimate (𝓝 (G y))) ∧ ∀ᶠ σ in galois_valuation_estimate, K.theta_pair_condition (c σ) k θ (φ σ) ∧
    AffineRelationSystem K k θ (φ σ) (block_diagonal_adjoint D q ρ) σ ∧ ∀ x ∈ block_diagonal_adjoint D q ρ, ‖φ σ x‖ ≤ C ∧ ∀ y ∈ D.X, HomogeneousEliminationData (φ σ x) (σ ∘ θ y) → ∃ d : RationalAndLocalMatrixData D, d.σ = σ ∧
      d.y = y ∧ d.y' = x ∧ K.theta_pair_condition d k θ (φ σ) ∧ d.h * (G y).map σ = d.s ^ (k * m) • ((c σ).h * G' σ x) ∧
        K.lam d ^ k = K.lam (c σ) ^ k := by
  obtain ⟨⟨_, -, g2, lift_compatibility_of_intertwining⟩, -⟩ := auxiliary_polynomial_substitution_1 D K _ _ _ B
  obtain ⟨⟨m, G⟩, g, symmetric_shear_conjugation⟩ := lift_compatibility_of_intertwining q hq
  replace g : EmbeddingParameters D (k * m) G := g2 _ g
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨T, hT, t0⟩ := b.model.exists_bounded_eliminant_of_invariant_family q hq
  choose O o φ h_loc_3617 h_mem_2215 using fun i => (transfer_definable_iff_from_distinguished_model D K k (θ · i) q hq (by
    simpa only [mul_one] using (pf D K _ _ _ B q hq 1).1 (θ · i) (by rw [mul_one]; exact finite_evaluation_comparison cn B i))).2.2 c h.1 h.2
  choose O' o' G' h_mem_1711 h_loc_19751 using fun a l => (transfer_definable_iff_from_distinguished_model D K _ _ q hq ((pf D K _ _ _ B q hq m).2 G g a l)).2.2 c h.1 h.2
  have matrix_reduction_of_auxiliary_bounds : ∀ f ∈ D.affine_pullback_mem, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  have derivation_coordinate_eq_sum : Tendsto (fun a i => φ i a.1 a.2) (galois_valuation_estimate ×ˢ 𝓝[D.X] q) (𝓝 (θ q)) := tendsto_pi_nhds.2 fun i =>
    tendsto_diagonal_of_uniform (h_mem_2215 i) (o i) (matrix_reduction_of_auxiliary_bounds _ (b.integral_of_derivation_valuation_bounds i) q hq) tendsto_fst tendsto_snd
  have deriv_eq_sub_base_value : Tendsto (fun a => (of fun i l => G' i l a.1 a.2)) (galois_valuation_estimate ×ˢ 𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun l => tendsto_diagonal_of_uniform (h_loc_19751 i l) (o' i l) (matrix_reduction_of_auxiliary_bounds _ (g.1 i l) q hq) tendsto_fst tendsto_snd
  have tensor_valuation_bound : Tendsto G (𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => matrix_reduction_of_auxiliary_bounds _ (g.1 i l) q hq
  have d0 : ∀ᶠ M in 𝓝 (G q), M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne symmetric_shear_conjugation
  obtain ⟨_, u1, _, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := eventually_prod_iff.1 ((deriv_eq_sub_base_value.eventually d0).and ((derivation_coordinate_eq_sum.eventually_ne (b.model.ne q hq)).and
    (((tendsto_finsetProd T fun i _ => tendsto_pi_nhds.1 derivation_coordinate_eq_sum i).eventually_ne t0).and
      (derivation_coordinate_eq_sum.norm.eventually_le_const (lt_add_one _)))))
  obtain ⟨ρ, -, n, -, s, -⟩ := (bounded_aeval_int D q hq).2.2.2 _ ((mem_subfield_of_algebraic_sequence.and (tensor_valuation_bound.eventually d0)).and ((eventually_all.2 o).and
    (eventually_all.2 fun i => eventually_all.2 (o' i))))
  obtain ⟨op, p0, -⟩ := blm_100 D q hq ρ
  refine ⟨ρ, ‖θ q‖ + 1, m, G, fun σ x i => φ i σ x, fun σ x => of fun i l => G' i l σ x, n,
    fun i => (h_mem_2215 i).mono fun x a => (s a).2.1 i, fun y a => ⟨(s a).1.2, fun x t => tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun l => tendsto_diagonal_of_uniform ((h_loc_19751 i l).mono fun x a => (s a).2.2 i l) (op y a).2 (matrix_reduction_of_auxiliary_bounds _ (g.1 i l) y a.1) tendsto_id t⟩,
    ((h.1.and u1).and ((eventually_all.2 h_loc_3617).and (eventually_all.2 fun i => eventually_all.2 (h_mem_1711 i)))).mono
      fun σ ⟨⟨a, a'⟩, e, e'⟩ => ?_⟩
  have := sp D K _ _ _ B (c σ) (fun x i => φ i σ x) m G (fun x => of fun i l => G' i l σ x) _ g (fun i => (e i).1)
    (fun i l => (e' i l).1) op (inter_self (block_diagonal_adjoint D q ρ) ▸ (bounded_aeval_int D q hq).2.2.1 q hq ρ) (a.2.2.1.symm ▸ (p0 n).1)
    fun x u => ⟨fun i => (e i).2 x ((s u).2.1 i), fun i l => (e' i l).2 x ((s u).2.2 i l)⟩
  rw [a.1] at this
  have v := fun x u => triple_sub_one_mul_eq_zero a' (s (a := x) u).1.1
  refine ⟨fun i => (e i).1, fun x u => ?_, fun x u => ⟨(v x u).2.2.2, fun y w => (this x u).2 y w (v x u).1⟩⟩
  obtain ⟨y, w, z⟩ := (this x u).1 𝒯 b ⟨T, hT, (v x u).2.2.1⟩ (v x u).2.1
  exact ((this x u).2 y w (v x u).1 z).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩
omit B
include rk
theorem height_bound_of_valuation_bounds (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (f670928 : idempotent_component_hom) (el : orthogonal_splitting_polynomial_estimate) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (sp : local_coordinate_bound_of_large_subset) (exists_unique_adic_variable_lift : differential_measure_bound_by_function) (un : siegel_family_polynomial_condition)
    (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (filtered_prime_power_condition : locally_uniform_convergence_of_uniform_on_nhd) (mt : analytic_polynomial_extension_property_1) : hypersurface_action_compatibility := by
  intro D K k r θ B p hp
  have ne := fun q => mab_100 jacobian_matrix_identity ch weighted_projectors_mul_inverse K hp.1 ((el D).1 p hp).1 (q := q)
  obtain ⟨c, hc⟩ := ne p hp.1
  obtain ⟨ρ, C, m, G, φ, G', n, t1, t2, g⟩ := exists_column_choice_for_det_product (K := K) cn jacobian_matrix_identity it bounded_aeval_int blm_100 B auxiliary_polynomial_substitution_1 pf transfer_definable_iff_from_distinguished_model sp hp.1 hc
  obtain ⟨op, p0, -⟩ := blm_100 D p hp.1 ρ
  obtain ⟨p0, co⟩ := p0 n
  have pre : ∀ ρ, IsPreconnected (block_diagonal_adjoint D p ρ) := fun ρ => inter_self (block_diagonal_adjoint D p ρ) ▸ (bounded_aeval_int D p hp.1).2.2.1 p hp.1 ρ
  have pu := pre ρ
  refine ⟨ρ, ?_⟩
  generalize block_diagonal_adjoint D p ρ = U at t1 t2 g op p0 co pu ⊢
  have matrix_reduction_of_auxiliary_bounds : ∀ f ∈ D.affine_pullback_mem, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  obtain ⟨S, hS⟩ : ∃ S : (ℂ ≃+* ℂ) → ℕ → differential_generation_condition D → differential_generation_condition D, ∀ σ w f f', (c σ).y' = p → K.J (c σ) w f f' → (∀ x ∈ U, analytic_at_point D f' x) →
      EqOn f' (S σ w f) U := ⟨fun σ w f => Classical.epsilon fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, analytic_at_point D f' x,
    fun σ w f f' e a b => by
      have := Classical.epsilon_spec (p := fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, analytic_at_point D f' x) ⟨f', a, b⟩
      exact (it D _).2.2 _ _ op pu (fun x u => ⟨b x u, this.2 x u⟩) p p0 (e ▸ (paired_splitting_comparison jacobian_matrix_identity a).1 this.1)⟩
  have h_loc_2333 : ∀ᶠ σ in galois_valuation_estimate, EqOn (fun y i => S σ k (θ · i) y) (φ σ) U := (hc.1.and g).mono fun σ a x u => funext fun i =>
    (hS σ k _ _ a.1.2.2.1 (a.2.1 i) (a.2.2.1.integral_of_derivation_valuation_bounds jacobian_matrix_identity i) u).symm
  have al : ∀ᶠ σ in galois_valuation_estimate, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) →
      (∀ i, K.J (c σ) (k * j i) (f i) (S σ (k * j i) (f i))) ∧ ∀ x ∈ U, ∃ d, EtaleSolution K k θ (φ σ) σ x d ∧
        ∀ i, K.J d (k * j i) (f i) (S σ (k * j i) (f i)) := (hc.1.and g).mono fun σ ⟨a, b⟩ ι _ j f h => by
    have frame_residual : (c σ).y' ∈ U := a.2.2.1.symm ▸ p0
    obtain ⟨f', u, v⟩ := affine_lie_morphism_of_torsion_fixed D K k r θ B (c σ) (φ σ) U ι j f op co (by rw [a.1]; exact b.2.1) frame_residual b.1 h
    rw [a.1] at v
    have e := fun i => hS σ _ _ _ a.2.2.1 (u i) fun x m => (v x m).elim fun d z => z.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (z.2 i)
    refine ⟨fun i => ad_intertwine_mul_vec jacobian_matrix_identity (u i) op frame_residual (e i), fun x m => ?_⟩
    obtain ⟨d, z, z'⟩ := v x m
    exact ⟨d, z, fun i => ad_intertwine_mul_vec jacobian_matrix_identity (z' i) op (z.2.1.symm ▸ m) (e i)⟩
  have cg : ∀ j f, FinitelyGeneratedRelAlgClosedBase D (k * j) f → ∀ q ∈ U, ∀ x, Tendsto x galois_valuation_estimate (𝓝[D.X] q) →
      Tendsto (fun σ => S σ (k * j) f (x σ)) galois_valuation_estimate (𝓝 (f q)) := fun j f h q hq x hx => by
    obtain ⟨A, a0, a⟩ := exists_uniform_lattice_bound_1 (K := K) jacobian_matrix_identity rk B h
    obtain ⟨O, o, f', u, v⟩ := (transfer_definable_iff_from_distinguished_model D K _ f p hp.1 ((pf D K _ _ _ B p hp.1 j).1 f h)).2.2 c hc.1 hc.2
    obtain ⟨ρ', -, n', -, s, -⟩ := (bounded_aeval_int D p hp.1).2.2.2 _ (inter_mem o (op p p0).2)
    obtain ⟨op', p1, -⟩ := blm_100 D p hp.1 ρ'
    have w := al.mono fun σ b => b Unit (fun _ => j) (fun _ => f) fun _ => h
    have z : ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ U, analytic_at_point D (S σ (k * j) f) x ∧ ‖S σ (k * j) f x‖ ≤ A * C ^ j := ((w.and a).and g).mono
      fun σ b x m => (b.1.1.2 x m).elim fun d e => ⟨e.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (e.2 ()), (b.1.2 x d _ _ e.1 (e.2 ())).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.2.2.2 x m).1 j) a0)⟩
    exact uniform_limit_local_bound filtered_prime_power_condition K op pu (fun x m => (it D f).1.1 h.1.1 x (op x m).1) z p0 (op' p (p1 n').1).2
      ((v.mono fun x m => (s m).1).congr ((((hc.1.and u).and w).and z).mono fun σ b => (it D _).2.2 _ _ op' (pre ρ')
        (fun x m => ⟨b.1.1.2.2 x (s m).1, (b.2 x (s m).2).1⟩) p (p1 n').1
          (b.1.1.1.2.2.1 ▸ (paired_splitting_comparison jacobian_matrix_identity b.1.1.2.1).1 (b.1.2.1 ())))) hq hx
  have : Nonempty (RationalAndLocalMatrixData D) := ⟨c (.refl ℂ)⟩
  suffices H : ∀ q ∈ U, ∃ d : (ℂ ≃+* ℂ) → RationalAndLocalMatrixData D, (∀ᶠ σ in galois_valuation_estimate, (d σ).σ = σ ∧ (d σ).y = q ∧ K.lam (d σ) ^ k = K.lam (c σ) ^ k) ∧
      Tendsto (fun σ => (d σ).y') galois_valuation_estimate (𝓝 q) ∧ Tendsto (fun σ => (d σ).h) galois_valuation_estimate (𝓝 1) ∧
      (∀ w f, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → ∀ᶠ σ in galois_valuation_estimate, K.J (d σ) w f (S σ w f)) ∧ ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ O, ∀ x' ∈ O,
        HomogeneousEliminationData (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x' by
    choose! d hd using H
    exact ⟨S, d, n, fun q hq => ⟨((hd q hq).1.and (hd p p0).1).mono fun σ a => ⟨a.1.1, a.1.2.1, a.1.2.2.trans a.2.2.2.symm⟩,
      (hd q hq).2⟩, fun ι _ j f h => (al.and h_loc_2333).mono fun σ a x m => ((a.1 ι j f h).2 x m).imp fun d z =>
        ⟨EtaleSolution.symplectic_similitude_restriction jacobian_matrix_identity z.1 op m a.2, z.2⟩⟩
  intro q hq
  have hx := (op q hq).1
  obtain ⟨c', hc'⟩ := ne q hx
  obtain ⟨ρ', _, _, _, ψ, _, n', s1, -, g'⟩ := exists_column_choice_for_det_product (K := K) cn jacobian_matrix_identity it bounded_aeval_int blm_100 B auxiliary_polynomial_substitution_1 pf transfer_definable_iff_from_distinguished_model sp hx hc'
  obtain ⟨op', q0, -⟩ := blm_100 D q hx ρ'
  obtain ⟨⟨x, x1, deformed_anticommutator⟩, O, o, weighted_polynomial_degree⟩ := exists_invertible_matrix_of_embeddings (K := K) jacobian_matrix_identity it B exists_unique_adic_variable_lift mt hx (inter_mem (op q hq).2 (op' q (q0 n').1).2)
    (fun i => ⟨(t1 i).mono inter_subset_left, (s1 i).mono inter_subset_right⟩)
    ((g.and g').mono fun σ a => ⟨fun y u => a.1.2.1 y u.1, fun y u => a.2.2.1 y u.2⟩)
  have nilpotent_ad_exp := x1.eventually (op q hq).2
  have : galois_valuation_estimate.NeBot := neBot_of_le (f := pure (RingEquiv.refl ℂ)) (le_inf ((pure_le_principal _).2 fun _ _ => rfl)
    (le_iInf fun z => tendsto_iff_comap.1 (tendsto_pure_nhds (fun σ : ℂ ≃+* ℂ => σ z) _)))
  obtain ⟨d, hd⟩ := (((g.and nilpotent_ad_exp).and ((hc'.1.and g').and deformed_anticommutator)).mono fun σ a => (a.1.1.2.2 _ a.1.2).2 q hx (by
    obtain ⟨-, ⟨⟨a1, a2, a3, -⟩, le_one_sub_inv_mul, -⟩, s, s0, e⟩ := a
    obtain ⟨s', s1, e'⟩ := PolynomialExpansion_8.elimination_of_theta_pair jacobian_matrix_identity le_one_sub_inv_mul
    rw [a1, a2, a3, e, smul_smul] at e'
    exact ⟨_, mul_ne_zero s1 s0, e'⟩)).choice
  have val : ∀ᶠ σ in galois_valuation_estimate, ∀ w f f', K.J (d σ) w f f' → σ (f q) = (d σ).s ^ w * f' (x σ) := hd.mono fun σ a w f f' h => by
    have := ((jacobian_matrix_identity D K _).2.2.2.1 _ _ _ h).2.2.1
    rwa [a.1, a.2.1, a.2.2.1] at this
  have sk : ∀ j, Tendsto (fun σ => (d σ).s ^ (k * j)) galois_valuation_estimate (𝓝 1) := fun j => by
    obtain ⟨_, b, -⟩ := B.1
    obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hx)
    have a := tendsto_diagonal_of_uniform (t1 i) (op q hq).2 (matrix_reduction_of_auxiliary_bounds _ (b.integral_of_derivation_valuation_bounds i) q hx) tendsto_id x1
    have := ((automorphism_eval_tendsto (θ q i)).div a n).pow j
    rw [div_self n, one_pow] at this
    refine this.congr' ?_
    filter_upwards [hd, val, a.eventually_ne n] with σ map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le
    exact (congrArg (· ^ j) ((div_eq_iff unit_equation_ratio_height_le).2 (determinant_product_equations_of_fintype _ _ _ (map_zeta_ratio_inv_action.2.2.2.1 i)))).trans (pow_mul _ _ _).symm
  refine ⟨d, hd.mono fun σ a => ⟨a.1, a.2.1, a.2.2.2.2.2⟩, (x1.mono_right nhdsWithin_le_nhds).congr'
    (hd.mono fun σ a => a.2.2.1.symm), ?_, ?_, _, inter_mem o (op q hq).2, (weighted_polynomial_degree.and h_loc_2333).mono fun σ a y u y' u' e =>
      a.1 y u.1 y' u'.1 (by rw [← a.2 u.2, ← a.2 u'.2]; exact e)⟩
  · have u := mul_nonsing_inv _ (t2 q hq).1.isUnit
    have := ((sk m).smul (hc.2.mul ((t2 q hq).2 x x1))).mul (analytic_det_and_inverse_entries (G q)⁻¹)
    rw [one_smul, one_mul, u] at this
    refine this.congr' (hd.mono fun σ a => ?_)
    beta_reduce
    rw [← a.2.2.2.2.1, mul_assoc, ← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one]
  rintro _ f ⟨j, rfl⟩ h
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨j₁, f₁, 𝒪, _, _, _, r1, def_101, -, ist_100, matrix_criterion_of_valuation_reduction, -⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) q hx
  have one : ∀ w f, ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D 1 w f y = f y := fun w f y u => by rw [analytic_matrix_data.K.height_estimate_transform, L.matrix_lift_one, analytic_matrix_data.K.variable_sub_one_mem cn u]
  have sep : ∀ᶠ σ in galois_valuation_estimate, ∀ β ∈ 𝒪, σ (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ q) = (d σ).s ^ (k * j₁) * S σ (k * j₁) f₁ (x σ) → β = 1 :=
    (eventually_all_finset _).2 fun β b => (eq_or_ne β 1).elim (fun z => .of_forall fun _ _ => z) fun z =>
      (((automorphism_eval_tendsto _).sub ((sk j₁).mul (cg j₁ f₁ r1 q hq x x1))).eventually_ne (sub_ne_zero.2 fun w => z (ist_100 b def_101
        (w.trans ((one_mul _).trans (one _ _ q hx).symm))))).mono fun σ w v => (w (sub_eq_zero.2 v)).elim
  filter_upwards [al, nilpotent_ad_exp, hd, val, sep] with σ a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack
  obtain ⟨d', u, v⟩ := (a1 Bool (cond · j j₁) (cond · f f₁) fun b => by cases b <;> assumption).2 _ a2
  obtain ⟨-, β, b, -, -, w⟩ := un D K k r θ B e (d σ) d' _ he a3.2.2.2.1 (u.1.trans a3.1.symm) (u.2.1.trans a3.2.2.1.symm) u.2.2
  obtain ⟨β', b', z⟩ := matrix_criterion_of_valuation_reduction β b
  obtain rfl := iterate_two_pow_le_ack β' b' ((congrArg σ (z q hx).1.symm).trans (le_one_sub_inv_mul _ _ _ ((w _ _ _).1 (v false))))
  exact symmetric_lift_of_box jacobian_matrix_identity ((w _ _ _).1 (v true)) fun y m => ((z y m).2 ()).trans (one _ _ y m)

end finite_scale_index.analytic_matrix_data.ContinuousAnalyticMaps
