import P.WeightedIrreducibilityBounds_M90463
import P.DistLeOfRareResidueError_M15574

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration K A
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M M' M'' : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q : WittCoordinateLift e} {α : transform_compatible D.n ℚ} {η : transform_compatible D.n (EventuallyRingHom p)}
  {a : AnalyticLocalSection e.w C e.s M} {b : AnalyticLocalSection e.w C e.s M'} {c c' : AnalyticLocalSection e.w C e.s 3} {h h' : transform_compatible e.s.N ℂ} {φ : b.R →+* a.R} {Γ : transform_compatible e.s.N a.R}

variable (e) in
abbrev commuting_span_involution_bound : transform_compatible e.s.N e.w.V →+* transform_compatible e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def exi_103 : ScaledLaurentMonomialData e.s.N e.s.m a.R := e.exi_103 a (Classical.epsilon (integral_matrix_polynomial_bound.Lift a))
theorem affine_lie_morphism_of_torsion_fixed (m : a ∈ e.𝒜 M) : integral_matrix_polynomial_bound.Lift a (Classical.epsilon (integral_matrix_polynomial_bound.Lift a)) := Classical.epsilon_spec (exists_lift_of_mem e m)
theorem projective_chart_valuation_estimate (m : a ∈ e.𝒜 M) : (exi_103 a).AffineRelationSystem p e.H e.μ ⊤ := affine_relations_of_lift e m (affine_lie_morphism_of_torsion_fixed m)
variable (e) in
structure AdicFiberLiftingHypotheses : Prop where
  K : ∀ Λ, PrimeAdicLiftingHypotheses p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, ControlledFiberMap p e.H (exi_103 a) e.valuation_ring_endomorphism x G) ∧ ∀ G, ControlledFiberMap p e.H (exi_103 a) e.valuation_ring_endomorphism x G → differential_family_bound p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, ControlledFiberMap p e.H (exi_103 a) e.valuation_ring_endomorphism x' G' → SelfAdjointLieProjection e.H (exi_103 a) (Ideal.span {(p : e.W)}) x x' Y → com_120 e.valuation_ring_endomorphism G G' Y
  G : ∃ c, BoundedAnalyticChart e.H c ∧ IsUnit (c.factorial : e.W)
  exists_bounded_degree_coefficients : automorphic_norm_condition_1
  hk : ∀ (P : WittCoordinateLift e) c x h, EtaleSolution P c x h → ∀ η ∈ e.eventual_transform_set, (∃ c' x' h', EtaleSolution (P.exists_congruent_factor η) c' x' h') ∧
    ∀ c' x' h', EtaleSolution (P.exists_congruent_factor η) c' x' h' → ∃ k ∈ growth_subalgebra.G e.H ⊤ e.w.V.toSubring, RingBifiltration e.H e.μ k ∧ h = h' * k
  exists_residue_hom : ∀ P Q : WittCoordinateLift e, CompatibleValuationFamily P Q → ∀ η ∈ fib_100 D p, CompatibleValuationFamily (P.exists_congruent_factor η) (Q.exists_congruent_factor η)
theorem prime_bound_of_valuation_reduction (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : valuation_reduction_principle) : uniform_matrix_algebra_condition fun e _ => AdicFiberLiftingHypotheses e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := bounded_analytic_chart_of_prime weighted_projectors_mul_inverse g.hH.1
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit), fun M a m x => (h2 ⊤ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ _ (projective_chart_valuation_estimate m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨curve_point_vanishing_of_fiber_hypotheses, h3, is_unit_factorial_of_lt_prime prod_vars_is_homogeneous (by omega) w.2.1⟩, exists_bounded_degree_coefficients,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure LocalAutomorphismCompatibility (α : transform_compatible D.n ℚ) : Prop where
  aut : valuation_transform_condition e.H ⊤ Γ
  nonarchimedean_sum_le_one_mul : commutator_eq_generator e.toLoc (exi_103 a) (exi_103 b) φ Γ
  ul : coordinate_subspace_1 p φ
  fb : ∀ x G G', ControlledFiberMap p e.H (exi_103 a) e.valuation_ring_endomorphism x G → ControlledFiberMap p e.H (exi_103 b) e.valuation_ring_endomorphism (x.comp φ) G' → com_120 e.valuation_ring_endomorphism G G' (Γ.map x)
  on : ∀ x y E, a.power_series_evaluation_condition x y E → ∃ E', b.power_series_evaluation_condition (x.comp φ) (trdeg_of_independent_coordinate_polynomials α y) E' ∧ E' * intermediate_field_of_polynomial_hypotheses α = commuting_span_involution_bound e (Γ.map x) * E
theorem integral_generator_mod_prime {x x' y E E'} (u : a.power_series_evaluation_condition x y E) (v : a.power_series_evaluation_condition x' y E') (n : IsBoundedIndependentPresentation x x') : x = x' :=
  ((a.scaled_ball_mean_le_integral x y E u y).1 (germ_expression_refl (integral_condition_of_series_eval u))).unique ⟨⟨E, u⟩, IsBoundedIndependentPresentation.exists_root_reflection_matrix⟩ ⟨⟨E', v⟩, n⟩
theorem fg_of_adjoin_ratios_eq_top {x x' : a.R →+* e.w.V} (n : IsBoundedIndependentPresentation x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ dist_le_of_observable_family_close (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.exists_unique_adic_variable_lift
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := homogeneous_relation_matrix (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (map_span_nat_cast_le y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, valuation_aeval_le_height_pow]; exact analytic_composition_bound (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ valuation_sub_lt_one_iff.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem val_151 (P : WittCoordinateLift e) : P.exists_congruent_factor 1 = P := congrArg (WittCoordinateLift.mk P.y · P.E) (mul_one _)
theorem one_mem_eventual_transform_1 : 1 ∈ e.eventual_transform_set := ⟨1, 1, 1, one_mem_matrix_set, orbit_approximation_even_scale, by rw [endpoint_order_one, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [transform_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem eventual_transform_mem_fiber (m : η ∈ e.eventual_transform_set) : η ∈ fib_100 D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ mul_mem_fiber_index (skew_adjoint_mem_fiber u) k.1
theorem conjugate_mem_level_subgroup (h3 : 3 < p) (u : WeightedPullbackData D D d α) (k : η ∈ exists_subgroup_matrix_decomposition D p (3 * (d * d))) : skew_adjoint_of_hermitian_contraction p α * (η * skew_adjoint_of_hermitian_contraction p α⁻¹) ∈ exists_subgroup_matrix_decomposition D p 3 := by
  have s : ∀ κ ∈ exists_subgroup_matrix_decomposition D p (3 * (d * d)), matrix_congruent_at_level 3 (skew_adjoint_of_hermitian_contraction p α * (κ * skew_adjoint_of_hermitian_contraction p α⁻¹)) 1 := fun κ k => by
    have := matrix_congruent_mul u.1 u.1 (fun _ => cartier_of_period_data u) (fun _ => cartier_of_period_data (exists_left_inverse_pullback u)) k.2.1
    rwa [one_mul, matrix_transform_mul_inverse u] at this
  refine ⟨mul_mem_fiber_index (skew_adjoint_mem_fiber u) (mul_mem_fiber_index k.1 (skew_adjoint_mem_fiber (exists_left_inverse_pullback u))), s _ k, unit_condition_iff_cartier.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_skew_adjoint_eq u, inv_eq_right_inv (pullback_factor_inv_mul u), mul_assoc]
  exact (valuation_condition_iff_cartier_1.1 (s _ (inv_mem_matrix_set h3 k)) q).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self

variable (E : AdicFiberLiftingHypotheses e)
include E
theorem AdicFiberLiftingHypotheses.binary_cubic_covariant_holds : 3 < p := (E.K ⊤).hp.2
theorem AdicFiberLiftingHypotheses.v : comm_ring_condition p e.w.V := (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.1
theorem AdicFiberLiftingHypotheses.coordinate_weight : comm_ring_condition p e.W := (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.1
theorem AdicFiberLiftingHypotheses.deriv_eval_eq_sum_linear_coeff_mul_deriv : BoundedMatrixComparison p (Ideal.span {(p : e.W)}) p := exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds E.coordinate_weight
theorem AdicFiberLiftingHypotheses.homogeneous_relation_matrix : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.exists_bounded_degree_coefficients.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem AdicFiberLiftingHypotheses.is_integral_quotient_of_prime_tests {R : Type} [CommRing R] {x x' : R →+* e.W} (n : IsBoundedIndependentPresentation (e.ι.comp x) (e.ι.comp x')) : dist_le_of_observable_family_close (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.homogeneous_relation_matrix ▸ fun u => (valuation_sub_lt_one_iff.2 n f).not_ge ((map_one e.v.ν).ge.trans (eval_eq_zero_iff_dvd.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem AdicFiberLiftingHypotheses.t {R : Type} [CommRing R] {m : ℕ} {a : ScaledLaurentMonomialData e.s.N m R} {x x' : R →+* e.W} {Y} (y : SelfAdjointLieProjection e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, weighted_irreducibility_of_prime_gt_three E.binary_cubic_covariant_holds, self_adjoint_lie_projection_map _ y (map_span_nat_cast_le _)⟩
theorem AdicFiberLiftingHypotheses.algebraic_independent_of_adjoin_eq_top (m : a ∈ e.𝒜 M) {ψ} (f : integral_matrix_polynomial_bound.Lift a ψ) {x G} : ControlledFiberMap p e.H (e.exi_103 a ψ) e.valuation_ring_endomorphism x G ↔ ControlledFiberMap p e.H (exi_103 a) e.valuation_ring_endomorphism x G :=
  have l := (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.1
  ⟨controlled_fiber_of_oscillation e (E.K ⊤) m f (affine_lie_morphism_of_torsion_fixed m) E.coordinate_weight l, controlled_fiber_of_oscillation e (E.K ⊤) m (affine_lie_morphism_of_torsion_fixed m) f E.coordinate_weight l⟩
theorem AdicFiberLiftingHypotheses.exists_invariant_of_bounded_degree (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : WeightedPullbackData D D d α) (o : integral_matrix_polynomial_bound.Over a b φ g α) :
    LocalAutomorphismCompatibility a b φ g.1 α := by
  have weighted_projectors_mul_inverse : valuation_transform_condition e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, differential_transform_compatible e.H (exi_103 a) (exi_103 b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have nonarchimedean_sum_le_one_mul : commutator_eq_generator e.toLoc (exi_103 a) (exi_103 b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (projective_chart_valuation_estimate m) A _ _ _ ⊤ φ _ (projective_chart_valuation_estimate m') fl
  refine ⟨weighted_projectors_mul_inverse, nonarchimedean_sum_le_one_mul, fun A _ I π x y d => (E.K ⊤).field_product_uniform_bound (projective_chart_valuation_estimate m) d (projective_chart_valuation_estimate m') weighted_projectors_mul_inverse (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := e.integral_matrix_bound_data.nat M M' a m b m' φ g α d c u o _ (affine_lie_morphism_of_torsion_fixed m')
    obtain ⟨Y, y, rfl⟩ := (E.algebraic_independent_of_adjoin_eq_top m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := nonarchimedean_sum_le_one_mul _ _ _ (x.comp ψ) (e.valuation_ring_endomorphism.comp x) Y Y' E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1 (self_adjoint_projection_replace y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix projection_eq_of_bracket_eq_zero).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [power_series_evaluation_unique E.binary_cubic_covariant_holds l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem AdicFiberLiftingHypotheses.comp {c : AnalyticLocalSection e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : LocalAutomorphismCompatibility a b φ Γ 1) (o' : LocalAutomorphismCompatibility b c φ' Γ' α) :
    LocalAutomorphismCompatibility a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨siegel_arithmetic_action_mul (map_aeval_matrix o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (projective_chart_valuation_estimate m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.nonarchimedean_sum_le_one_mul A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.nonarchimedean_sum_le_one_mul A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, map_zeta_ratio_inv_action, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, tez_100, rfl⟩ := o.ul A I π x z d map_zeta_ratio_inv_action
    exact ⟨w, tez_100, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [com_120, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [trace_one_ne_zero_of_finite_extension] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, transform_single_one, Matrix.mul_one]⟩
theorem AdicFiberLiftingHypotheses.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : LocalAutomorphismCompatibility a b φ Γ α) {x x' : a.R →+* e.w.V} (n : IsBoundedIndependentPresentation x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := fg_of_adjoin_ratios_eq_top n; MonotoneOrbitBounds.inj E.v (E.K ⊤) (projective_chart_valuation_estimate m) (projective_chart_valuation_estimate m') o.ul u v w z
theorem AdicFiberLiftingHypotheses.exists_lift_of_comp (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : LocalAutomorphismCompatibility a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := exists_etale_polynomial_map E.exists_bounded_degree_coefficients PolynomialSpecialization_13.exists_polynomial_split_frame e.toLoc a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift z
  obtain ⟨w, tez_100, rfl⟩ := o.ul _ _ _ y x E.deriv_eval_eq_sum_linear_coeff_mul_deriv (analytic_matrix_bounds_symm (E.is_integral_quotient_of_prime_tests (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix).bounded_correspondence_of_common_source (valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds (weighted_irreducibility_of_prime_gt_three E.binary_cubic_covariant_holds).weight_lt_of_boundary_bound fun f =>
    map_span_nat_cast_le e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (tez_100 f) :)))) u, rfl⟩
theorem AdicFiberLiftingHypotheses.etale_solution_reindex_iff {x x'} (u : EtaleSolution P c x h) (v : EtaleSolution P c x' h') (n : IsBoundedIndependentPresentation x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', F', w', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨d, cd, α, hk, t1, t2, matrix_submodule_bound_combined⟩ := eq_trans_1 (equivalence_symm w) w'
  obtain ⟨γ, g, rfl⟩ := exists_witness_of_equiv_pullbacks hk cd three_pos (curve_point_vanishing_of_fiber_hypotheses E.binary_cubic_covariant_holds) (mem_level_three_decomposition E.binary_cubic_covariant_holds k ((show a' = _ from t2) ▸ k'))
  have ist_100 := evaluation_condition_mul_transform g (show c.power_series_evaluation_condition x' (arithmeticAction_1 γ y) F' from matrix_action_eq_arithmetic_action γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := integral_generator_mod_prime o ist_100 n
  exact ⟨rfl, mul_right_cancel_of_evaluation o (by
    rw [← show h' * (F' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans matrix_submodule_bound_combined, ← power_series_evaluation_unique E.binary_cubic_covariant_holds dvd_rfl o ist_100])⟩
theorem AdicFiberLiftingHypotheses.exists_integral_commutator_expansion {x x'} (u : EtaleSolution P c x h) (u' : EtaleSolution (P.exists_congruent_factor η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, LocalAutomorphismCompatibility a c φ Γ 1 ∧
    LocalAutomorphismCompatibility a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * commuting_span_involution_bound e (Γ.map z) = h' * commuting_span_involution_bound e (Γ'.map z) ∧ ∀ Q z' k k', CompatibleValuationFamily Q P →
      IsBoundedIndependentPresentation z z' → EtaleSolution Q c (z'.comp φ) k → k * commuting_span_involution_bound e (Γ.map z') = k' * commuting_span_involution_bound e (Γ'.map z') → EtaleSolution (Q.exists_congruent_factor η) c' (z'.comp φ') k' := by
  have h3 := E.binary_cubic_covariant_holds
  obtain ⟨y, a₀, F, w, com_109, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', F', w', shifted_commutator_sandwich_eq_zero, o'⟩ := exists_data_of_etale_solution u'
  obtain ⟨d, cd, β, hk, (rfl : y' = trdeg_of_independent_coordinate_polynomials β y), (rfl : a' = skew_adjoint_of_hermitian_contraction p β * (a₀ * η)), (t : h' * F' * intermediate_field_of_polynomial_hypotheses β = h * F)⟩ :=
    eq_trans_1 (equivalence_symm (congruent_factor_compatibility w η)) w'
  have X := mem_domain_of_admissible (integral_condition_of_series_eval o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, map_tensor_action_1, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, combine_algebra_blocks, coordinate_values, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d 1 y c u.1 x F c1 cd (weighted_pullback_self hk.1) X ((trace_one_ne_zero_of_finite_extension y).symm ▸ o)
  obtain ⟨f, matrix_coordinate_polynomial_of_nondegenerate, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.integral_matrix_bound_data.meet _ a map_tensor_action_1 b combine_algebra_blocks ξ coordinate_values y G G' s s'
  have def_101 := E.comp combine_algebra_blocks (E.exists_invariant_of_bounded_degree matrix_coordinate_polynomial_of_nondegenerate combine_algebra_blocks l c1 orbit_approximation_even_scale r') (E.exists_invariant_of_bounded_degree combine_algebra_blocks u.1 l c1 orbit_approximation_even_scale v')
  have ist_100 := E.comp map_tensor_action_1 (E.exists_invariant_of_bounded_degree matrix_coordinate_polynomial_of_nondegenerate map_tensor_action_1 l c1 orbit_approximation_even_scale r) (E.exists_invariant_of_bounded_degree map_tensor_action_1 u'.1 l cd hk v)
  refine ⟨_, f, matrix_coordinate_polynomial_of_nondegenerate, z, _, _, _, _, β, def_101, ist_100, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨constraint_indicator_product, p1, bracket_quadratic_form_le⟩ := def_101.on z y _ s''
    obtain ⟨joint_observable_filtration, p2, definable_formula_exists_arrays⟩ := ist_100.on z y _ s''
    rw [trace_one_ne_zero_of_finite_extension] at p1
    refine mul_right_cancel_of_evaluation s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← bracket_quadratic_form_le, ← definable_formula_exists_arrays, transform_single_one, Matrix.mul_one, power_series_evaluation_unique h3 dvd_rfl p1 o, power_series_evaluation_unique h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := exists_data_of_etale_solution q
  obtain ⟨γ, g, sp, cg⟩ := local_pair_of_subgroup h3 R (matrix_relation_of_eq w₁) (matrix_relation_of_eq w) k₁ com_109 (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨h_loc_21597, G₁, s₁, n'⟩ := exists_independent_evaluation s'' (germ_expression_bound_transport sp)
  obtain ⟨constraint_indicator_product, p1, bracket_quadratic_form_le⟩ := def_101.on h_loc_21597 _ _ s₁
  obtain ⟨joint_observable_filtration, p2, definable_formula_exists_arrays⟩ := ist_100.on h_loc_21597 _ _ s₁
  rw [trace_one_ne_zero_of_finite_extension] at p1
  obtain rfl := E.inj matrix_coordinate_polynomial_of_nondegenerate u.1 def_101 (n'.bounded_correspondence_of_common_source n) (integral_generator_mod_prime p1 (evaluation_action g o₁) fun f => n'.bounded_correspondence_of_common_source n _)
  have κ := mul_mem_matrix_set (mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g)) k₁) (inv_mem_matrix_set h3 com_109)
  refine etale_solution_of_power_series u'.1 (eq_trans_1 (congruent_factor_compatibility w₁ η) ⟨_, cd.mul_left c1, _, weighted_pullback_comp hk (exists_intertwining_congruence_element g), by rw [action_iff_mul_action, matrix_action_eq_arithmetic_action]; rfl, ?_, ?_⟩)
    (mul_mem_matrix_set (conjugate_mem_level_subgroup h3 hk ⟨κ.1, sq d ▸ mul_inv_of_mem_fiber h3 com_109.1 ▸ conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 com_109.2.2) cg, κ.2.2⟩) shifted_commutator_sandwich_eq_zero) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [local_matrix_map_mul, mul_assoc]
    rw [← mul_assoc _ (skew_adjoint_of_hermitian_contraction p β), pullback_factor_inv_mul hk, one_mul, ← mul_assoc _ a₀, inv_mul_of_mem_fiber h3 com_109.1, one_mul]
  · change k' * joint_observable_filtration * _ = k * F₁
    rw [matrix_lift_mul_2, ← Matrix.mul_assoc, Matrix.mul_assoc k', definable_formula_exists_arrays, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← bracket_quadratic_form_le, transform_single_one, Matrix.mul_one,
      power_series_evaluation_unique h3 dvd_rfl p1 (evaluation_action g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_mul_inv_and_inv_mul, pullback_inverse_mul (exists_intertwining_congruence_element g), Matrix.mul_one]

end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
