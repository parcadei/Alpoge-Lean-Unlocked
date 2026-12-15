import P.LocalComponentLifting_M45324

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses ValuativeRankOneBounds)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n N : ℕ} {c : WeightedAutomorphyFactor μ n} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ψ : T.F →+* μ.M} {x : T.X}

theorem projection_mem (o : ProjectiveRealization T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem generated_algebra_of_eval_ne_zero (a : ArithmeticConvexChart m n) (h : T.ev x a.u ≠ 0) : a.GeneratedFunctionAlgebra x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem chart_element_mem_group (a : ArithmeticConvexChart m n) : a.u ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := Alg_100) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin Alg_100 (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem integral_matrix_of_etale_solution (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) {a : ArithmeticConvexChart m n} {ε} (h : a.EtaleSolution x ε) (f : a.A) : IntegralMatrixHypotheses μ (o.pr x) (ψ f) (ε f) :=
  (transcendence_basis_specialization_step.val _ _ _).1 (val_bot_of_val (h.2 f))
theorem continuous_on_section_eval (K : ScaledLaurentMonomialData D) (o : ProjectiveRealization T D) {j : ℕ} {u : T.R} (h : T.ideal_tuple_condition j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.exists_finite_valuation_neighborhood u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact analytic_on_complex_ball.P.continuous_on_directional_derivative K.toHomogeneousConePresentation ((o.exists_valuation_comparison_family M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem differentiable_chart_and_eventual_inverse (K : ScaledLaurentMonomialData D) {w : ℂ → complex_coordinate_condition D.n ℝ} (h : D.PowerSeriesIntegralModel w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.norm_bound_operator_action.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem has_deriv_at_basis_expansion {w : ℂ → complex_coordinate_condition D.n ℝ} (h : D.PowerSeriesIntegralModel w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.EquivariantDomainMap (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := differentiable_chart_and_eventual_inverse K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((analytic_matrix_data.Ab.analytic_iff_analytic_at_chart K.toHomogeneousConePresentation r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (IntegralMatrixHypotheses.pol_100 r.1 (fun j => IntegralMatrixHypotheses.mul r.1 ⟨orbit_stable_under_action r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure ModularDivisibilityData (a : ArithmeticConvexChart m n) (P : BoundedMatrixComparison a.A N n) (c : WeightedAutomorphyFactor μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.AffineRelationSystem
  is_unit_of_invertible_change : a.BaseChangeCompatibility P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  weierstrass_invariants_and_torsion_mem : ∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem matrix_comparison_of_local_data (mul_le_small_rpow : intermediate_field_valuation_bound_6) (va : prime_field_principle) (pt : etale_solution_specialization_lift) (hk : differential_lie_comparison_factorization) (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) {a a' : ArithmeticConvexChart m n} {P P' c' 𝓔 h_arg_10157} (h : ModularDivisibilityData (N := N) o ψ a P c 𝓔)
    (h' : ModularDivisibilityData (N := N) o ψ a' P' c' h_arg_10157) (g : T.G) (π) (p : Int_100 g π) : ∃ e, P.DifferentialLieComparison a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : transform_compatible N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        h_arg_10157.map (μ.val (o.pr (g • x))) * intermediate_field_of_polynomial_hypotheses (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := transcendence_basis_specialization_step.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.toConvexCoordinateChart a'.toConvexCoordinateChart c c' _ _ P P' 𝓔 h_arg_10157 g π π' transcendence_basis_specialization_step h.ok h'.ok h.is_unit_of_invertible_change h'.is_unit_of_invertible_change
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.weierstrass_invariants_and_torsion_mem x (generated_algebra_of_eval_ne_zero a u)
  have r' := h'.weierstrass_invariants_and_torsion_mem _ (generated_algebra_of_eval_ne_zero a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => integral_matrix_of_etale_solution transcendence_basis_specialization_step
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => integral_matrix_of_etale_solution transcendence_basis_specialization_step
  rw [o.eqv] at r' t' ⊢
  have matrix_map_mul_1 := fun y {B : Subring T.F} {P : BoundedMatrixComparison B N n} {c : WeightedAutomorphyFactor μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.EquivariantDomainMap y)
    (v : ∀ f : B, IntegralMatrixHypotheses μ y (ψ f) (ε f)) =>
    basis_vector_mem_of_rows_mem (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (matrix_action_apply_mem r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => surjective_of_integral_lie_realization va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (is_unit_det_action g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (transport_derivation_apply_2 _ _).symm
  have s := (mul_le_small_rpow N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← transition_matrices_mul_eq_one c (pull c' (is_unit_det_action g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((equivariant_domain_pullback c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (transcendence_basis_specialization_step.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (is_complex_matrix_lift.mul r.1 (S := h_arg_10157.map π') (fun i k => have q := (pl _).1.2 (matrix_map_mul_1 _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (is_complex_matrix_lift.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨matrix_map_mul_1 _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem congruence_orbit_bound {s : ValuativeRankOneBounds} (mul_ad_eq_zero_of_weights : (scaled_mul_mem_filtration s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : BoundedMatrixComparison A s.N n} {ε : A →+* ℂ} {g : transform_compatible s.N ℂ}
    (gi : rational_matrix_algebra_extension_condition P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : complex_coordinate_condition s.N ℂ} {e : transform_compatible s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, analytic_at_of_local_condition, l1⟩ := exists_additive_map_algebraic_kernel
  let e₁ : transform_compatible s.N Alg_100 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = Alg_100.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply Alg_100.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [BoundedMatrixComparison.ad, matrix_relation_combine, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((analytic_at_of_local_condition _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← ad_zero_2 (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration s.L S).det = ((scaled_mul_mem_filtration s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration s.L ℤ)).symm
  exact (analytic_at_of_local_condition _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (ad_injective (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ mul_ad_eq_zero_of_weights)))) this)) i)

theorem polynomial_condition_of_differentiability : multivariate_polynomial_condition_86 := fun c2 el mul_le_small_rpow derivative_transformed_section fs va weighted_product_pos_and_bound pt mul_idempotent_both ln adjoin_image_eq_top_of_base_change sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := mul_idempotent_both D K
  obtain ⟨ψ, transcendence_basis_specialization_step⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, finite_closure_of_mul_sub_mul⟩ := sp D
  suffices ∀ x, ∃ a : FermionicVacuumRelations o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, ModularDivisibilityData o ψ a.toArithmeticConvexChart a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨chart_element_mem_group _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, transcendence_basis_specialization_step.cm, fun i j g π p => by
      simpa only [a3] using matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, affine_relation_system_and⟩ := ((va T).2.2 m s.m).1 (finite_closure_of_mul_sub_mul.1.trans o.can.2.symm) x
  obtain ⟨c, hc, weierstrass_invariants_and_torsion_mem⟩ := transcendence_basis_specialization_step.co _ a₀
  obtain ⟨L, h_arg_874, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, h_arg_8289, hs, h_loc_18530⟩ := adjoin_image_eq_top_of_base_change T D o m K μ ψ _ a₀ c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL s E₀ finite_closure_of_mul_sub_mul
  obtain ⟨τ, h_le_4636⟩ := ta D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul T o m K μ ψ a₀ c x L P₀ 𝓔 transcendence_basis_specialization_step weierstrass_invariants_and_torsion_mem affine_relation_system_and hL h_arg_8289 h_loc_18530
  obtain ⟨S, hS⟩ := derivative_transformed_section _ _ L { P₀ with τ := τ } 𝒬 ⟨h_arg_8289.1, h_arg_8289.2, h_arg_8289.3, h_arg_8289.4, h_arg_8289.5, h_arg_8289.6, h_arg_8289.7⟩
  obtain ⟨a, rfl, nilpotent_ad_exp, subring_mem_of_generators⟩ := weighted_product_pos_and_bound T m _ a₀ x (S.image Subtype.val) affine_relation_system_and fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨exists_common_period_mod_ideal, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x nilpotent_ad_exp).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, subring_mem_of_generators _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : ModularDivisibilityData o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, weierstrass_invariants_and_torsion_mem,
    (real_comp_embedding (φ := ψ.comp L.subtype) up ⟨h_loc_18530.1, h_loc_18530.2⟩ :)⟩
  have eval_annihilator_eq_zero_iff : polynomial_matrix_compatibility P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_le_4636 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← subst_map (ψ.comp L.subtype), MvPolynomial.map_map, subst_map]; rfl
  have f := fun x ε (h : a.EtaleSolution x ε) => fr D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul K μ c a.A P _ 𝓔 _ ε ok dt.re (weierstrass_invariants_and_torsion_mem x (generated_algebra_of_eval_ne_zero a h.1)) (integral_matrix_of_etale_solution transcendence_basis_specialization_step h)
  have iso : ∀ x ε, a.EtaleSolution x ε → ∃ g, OrderedFamilyIso P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 eval_annihilator_eq_zero_iff).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.is_unit_of_invertible_change, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q eval_annihilator_eq_zero_iff).1, fun γ p => ?_, fun integral_projection_criterion z hd => ?_⟩, fun x w u localize_at_element wei_121 => ?_⟩,
    nilpotent_ad_exp, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => nilpotent_ad_exp (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ integral_extension_map_1 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← substitution_comp_1, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (chart_element_mem_group a γ p ▸ (T.eval_smul_transform γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => fixed_of_conjugate_fixed q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.is_unit_of_invertible_change b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (mul_le_small_rpow _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : transform_compatible s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, BoundedMatrixComparison.estimate_of_single_depth_weight]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((transcendence_basis_specialization_step.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (is_complex_matrix_lift.tendsto_of_flat_valuation_transfer (projection_mem o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (projection_mem o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (exists_coprime_multiplier a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ Q : Polynomial ℚ, V * intermediate_field_of_polynomial_hypotheses (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show intermediate_field_of_polynomial_hypotheses _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine congruence_orbit_bound (sh.exists_uniformization_lattice.1 ▸ sh.exists_uniformization_lattice.2.1.scaled_mul_mem_filtration) gi (fun f => integral_projection_criterion _ _ (val_bot_of_val (h.2 f))) (fun i j => integral_projection_criterion _ _ (v i j)) Q
      (gi.1.mul_left_cancel (analytic_growth_of_local_bounds (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← exists_uniform_valuation_bound_of_is_algebraic, ← a3]
    exact congrArg (fun M : transform_compatible D.n ℂ => g * (V * M)) (map_matrix_ad (Rat.castHom ℂ) z).symm
  · have exists_ring_maps_with_nilpotent_images : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := differentiable_chart_and_eventual_inverse K localize_at_element (Metric.mem_ball_self one_pos)
      wei_121 ▸ ((analytic_matrix_data.Ab.tendsto_chart_point_within K.toHomogeneousConePresentation (localize_at_element.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_on_section_eval K o a.hu.1 _
      (projection_mem o x)).tendsto.comp exists_ring_maps_with_nilpotent_images).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (localize_at_element.2.1 z p1)).1
    have r := e ▸ weierstrass_invariants_and_torsion_mem _ (generated_algebra_of_eval_ne_zero a p2)
    have v := e ▸ integral_matrix_of_etale_solution transcendence_basis_specialization_step h
    have h_loc_19584 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (integral_matrix_of_etale_solution transcendence_basis_specialization_step (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (localize_at_element.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_at_basis_expansion localize_at_element p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_at_basis_expansion localize_at_element p1 r (h_loc_19584 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (is_complex_matrix_lift.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_loc_19584 i k, rfl⟩) i k).2)

end finite_scale_index.valuation_matrix_subring.P
