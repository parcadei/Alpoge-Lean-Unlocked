import P.ExistsFiniteFiberOffExceptionalSet_M36106
import P.FgAdjoinAndIsTranscendenceBasis_M88921
import P.IsIntegralOfPrimeLocalTests_M83796
import P.BoundedLatticePairs_M92253
import P.ExistsChartForParameterFiber_M80341
import P.ExistsQuarticDuplicationMatrix_M87029

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.PolynomialRegularity
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.integer_exponent_data.B Filter
open finite_scale_index.integer_exponent_data.G (IrreducibleChartCriterion period_comparison_family mk matrix_lattice_of_coprime_level extension_apply_of_mem_2 mul_mem_evaluation_subspace_1)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition pull_differentiable_germ_iff exists_bounded_polynomial_coefficients)
open finite_scale_index.fib_100.Ab (exists_fraction_of_adjoin_eq lam)
open finite_scale_index.exists_large_orbit_image_subset (homogeneous_aeval_mul)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D D₁ : IsHypersurfacePresentation} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : complex_coordinate_condition D.n ℝ} (l : Top.AffineLieMorphism D₁ D α z)
include l

open Complex in
theorem affine_pullback_mem_1 (Y : IrreducibleChartCriterion) {f : complex_coordinate_condition D.n ℝ → ℂ} (k : f ∈ D.affine_pullback_mem) : (fun y => f (exists_positive_trace_ratio α *ᵥ y + z)) ∈ D₁.affine_pullback_mem := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_reduction_of_auxiliary_bounds D₁) (Y.matrix_reduction_of_auxiliary_bounds D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, exists_positive_trace_ratio α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (exists_positive_trace_ratio α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c').1 o).comp (f := fun v => c'.cd (exists_positive_trace_ratio α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := exists_fraction_of_adjoin_eq c' Y.hc Y.ce (m v h)
    have a1 : (exists_positive_trace_ratio α).map ofReal * D₁.complex_structure_intertwine (c.pt v) = D.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ c.pt v + z) * (exists_positive_trace_ratio α).map ofReal := by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, L.ad_complexification]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((fib_100.int_102.real_extension_intertwines_ad l.lie _).trans (by
        rw [L.ad_add_3, Matrix.add_mul, l.exists_common_valuation_denominator.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (exists_positive_trace_ratio α).map ofReal * D₁.pm (c.pt v) = D.pm (exists_positive_trace_ratio α *ᵥ c.pt v + z) * (exists_positive_trace_ratio α).map ofReal := by
      simp only [IsHypersurfacePresentation.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize exists_positive_trace_ratio α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.ana_103.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp
        (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate Y.hc Y.ce exists_bounded_polynomial_coefficients (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, dot_product_singleton_words, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.ana_103.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, dot_product_singleton_words, L.complexify_mul_vec_1, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖exists_positive_trace_ratio α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.IntegralPolynomialMatrices fib_100 in
theorem transfer_invariant_valuation_predicate (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : fib_100.tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (C : D.LevelIndexedCoordinateFamily) (C₁ : D₁.LevelIndexedCoordinateFamily) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) Alg_100), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (exists_positive_trace_ratio α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, valuation_bound_polynomial_eval⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, transfer_invariant_valuation_predicate⟩ := (canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).1 U α
  have h_loc_9297 := ((canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).2.2 U α G transfer_invariant_valuation_predicate).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D₁).2.2 ⊤ D₁.y₀ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩⟩
  obtain ⟨valuation_le_of_map_le, partial_derivative_relations⟩ := translated_lie_morphism_condition l.lie l.exists_common_valuation_denominator cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, transfer_definable_iff_from_distinguished_model⟩ := affine_lie_morphism_of_torsion_fixed D₁ D E e valuation_bound_polynomial_eval C₁ C 3 U α G y₁ _ three_pos dvd_rfl partial_derivative_relations transfer_invariant_valuation_predicate
  have sg : ∀ y y', exists_generators_with_coordinate_ratios e (C₁.θ 3) (C.θ 3) (thi_100 e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply]
  refine (exists_nearby_value_with_bounded_finset (z := z) e lp valuation_bound_polynomial_eval h_loc_9297 y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(valuation_bound_polynomial_eval.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (exists_generators_with_coordinate_ratios e (C₁.θ 3) (C.θ 3) (thi_100 e x x'))).toLinearMap)).2 ?_ (transfer_definable_iff_from_distinguished_model cm valuation_le_of_map_le n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, definable_formula_exists_arrays d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective bracket_quadratic_form_le) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (eva_104 _ (local_approximation_bound.subset_group_saturation _ _ ⟨(valuation_bound_polynomial_eval.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [gluing_exception_measure, h_loc_9297, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) {C : D.LevelIndexedCoordinateFamily} {M : ℕ} {m : T.PadicComplexRealization}
theorem polynomial_eval_mem_pullback (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ intertwining_condition D := by
  obtain ⟨N, g, d, rfl⟩ := T.transfer_invariant_valuation_predicate f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => aeval_conjugate_diagonal (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (intertwining_condition D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.exists_finite_valuation_neighborhood (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.exists_valuation_comparison_family M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem exists_scaled_theta_polynomials (exists_rational_intertwiner_of_weight_vanishing : integer_exponent_data.analytic_differential_condition_101) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ Alg_100) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := exists_signed_level_realization (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := eval_coordinate_ne_zero (admissible_weight.val_151 D).choose_spec p t is exists_rational_intertwiner_of_weight_vanishing 3 A three_pos dvd_rfl l
  simp only [admissible_weight.field_range_le_of_ratios_generate, admissible_weight.trace_one_ne_zero_of_finite_extension] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (lie_action_mem (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.norm_kronecker_eq_mul g).1 k).imp fun _ => And.imp_left fun s => fib_100.generated_le_of_subset t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem chart_criterion_of_matrix_extension (Y : IrreducibleChartCriterion) (real_imag_entry_realizations : integer_exponent_data.analytic_integral_condition) (exists_rational_intertwiner_of_weight_vanishing : integer_exponent_data.analytic_differential_condition_101) (pd : fib_100.matrix_function_bound) (lp : fib_100.analytic_polynomial_condition_17) (canonical_height_estimate : fib_100.even_theta_number_field_differential_condition) (sp : fib_100.tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : fib_100.matrix_extension_hypothesis) (definable_vector_combination : extension_with_monic_germ_criterion) :
    parametrization_local_valuation_condition := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_loc_17521 α z l
  obtain ⟨T', m', e, can, definable_vector_combination⟩ := definable_vector_combination D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_loc_17521
  obtain ⟨c, -⟩ := Y.matrix_reduction_of_auxiliary_bounds D₁
  haveI := integer_exponent_data.G.prime_quotient_substitution_relations Y (D := D₁)
  haveI := integer_exponent_data.G.isi_100 c Y real_imag_entry_realizations
  choose τ h_loc_8968 using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (lie_action_mem x)).1
  have zero_free_polydisc_iff_ring_bifiltration : ∀ {T D} (o : ProjectiveRealization T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have scaled_det_eq_of_mem_span : ∀ f, (fun y => T.ev (o.sec (exists_positive_trace_ratio α *ᵥ y + z)) f) ∈ D₁.affine_pullback_mem := fun f => by simpa only [one_smul] using affine_pullback_mem_1 l Y (polynomial_eval_mem_pullback o 1 f)
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ S : RationalBoxApproximation m m₁ (period_comparison_family D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (exists_positive_trace_ratio α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, lie_action_mem x⟩, τ, _, fun x => (h_loc_8968 x).symm, fun t y => ⟨Subtype.ext (zero_free_polydisc_iff_ring_bifiltration o₁ t y y.2), (inv_mul_eq_one.1 (admissible_weight.scalar_eq_one_of_eval_eq (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((h_loc_8968 _).trans (by rw [zero_free_polydisc_iff_ring_bifiltration o₁ t y y.2]))]))⟩, fun t f => (mk (polynomial_eval_mem_pullback o₁ t f)).2,
      fun f => (mk (scaled_det_eq_of_mem_span f)).2, fun x₁ => ⟨_, (transfer_invariant_valuation_predicate l Y.polynomial_continuity_condition_holds_1 pd lp canonical_height_estimate sp affine_lie_morphism_of_torsion_fixed C C₁ (lie_action_mem (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (lie_action_mem x)).1).imp fun s q => ⟨_, ⟨_, ⟨lie_action_mem x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (exists_scaled_theta_polynomials exists_rational_intertwiner_of_weight_vanishing p t is x) (exists_scaled_theta_polynomials exists_rational_intertwiner_of_weight_vanishing p₁ t₁ h_loc_17521 x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (adjoint_conjugate_bracket_coordinates m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← homogeneous_aeval_mul a]
          simp only [map_mul, MvPolynomial.aeval_rename, adjoint_conjugate_bracket_coordinates, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, zero_free_polydisc_iff_ring_bifiltration o₁ t y y.2, zero_free_polydisc_iff_ring_bifiltration o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, exi_122, N, W, ok, local_orbit_comparison⟩ := S.exists_ring_model_of_galois_rat_func
  choose ι n0 using fun y => m.ne_zero_of_order_eq_one (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => matrix_lattice_of_coprime_level (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (pull_differentiable_germ_iff c).1 (scaled_det_eq_of_mem_span (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := mul_vec_eq_zero_of_det_ne_zero _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((pull_differentiable_germ_iff c).1 (mul_mem_evaluation_subspace_1 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [extension_apply_of_mem_2 _ (c.bij.1 u r).1, ws, RationalBoxApproximation.η, mul_vec_eq_zero_of_det_ne_zero]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[Alg_100] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.recursive_weight_bound
  have ev : ∀ a j f, T.ideal_tuple_condition j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (weight_eq_monomial d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.ideal_tuple_condition j f → SurjectiveParabolicLieEndomorphism (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.ideal_tuple_condition j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((definable_vector_combination _ _ (hm a j f d)).2 ⟨(pull_differentiable_germ_iff c).2 ((((hs a).pow j).mul ((pull_differentiable_germ_iff c).1 (scaled_det_eq_of_mem_span f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, extension_apply_of_mem_2 _ (c.bij.1 v h).1, mul_vec_eq_zero_of_det_ne_zero]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => eq_of_agree_on_eigenvectors (congrFun q)).symm
  have h_loc_5319 : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.generated_subring_le (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.map_zeta_ratio_inv_action i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.map_zeta_ratio_inv_action i), σ, ws, RationalBoxApproximation.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.transfer_invariant_valuation_predicate f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.is_integral_over_top (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_loc_5319 ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨exi_122, fun a j f d =>
    ⟨(h_loc_5319 ⟨_, r a f⟩).symm.subst (motive := SurjectiveParabolicLieEndomorphism _) (hm a j f d), fun y => (congrFun (h_loc_5319 _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (local_orbit_comparison (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((definable_vector_combination j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (mul_vec_eq_zero_of_det_ne_zero _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end finite_scale_index.ValuationLinearAlgebra.PolynomialRegularity
