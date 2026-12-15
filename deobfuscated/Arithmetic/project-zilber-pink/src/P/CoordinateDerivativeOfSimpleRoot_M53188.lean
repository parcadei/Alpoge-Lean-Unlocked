import P.FormalPointLift_M42851
import P.ExistsUniformBoundOfSmallSqIntegral_M77099
import P.FieldRangeLeOfRatiosGenerate_M20186

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.M
open finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.L Matrix Topology Filter MvPolynomial
open analytic_on_complex_ball.P (intertwining_condition)

variable {D : IsHypersurfacePresentation} {PeriodGrowthBounds : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {M k κ : ℕ} {f f' : complex_coordinate_condition D.n ℝ → ℂ} {w : ℂ → complex_coordinate_condition D.n ℝ} {ε : ℝ}
theorem tripotent_decomposition_mul (a : D.OrthogonalTripotentDecomposition M k f) (b : D.OrthogonalTripotentDecomposition M κ f') : D.OrthogonalTripotentDecomposition M (k + κ) fun x => f x * f' x :=
  ⟨(intertwining_condition D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem orthogonal_decomposition_pow (a : D.OrthogonalTripotentDecomposition M k f) (n : ℕ) : D.OrthogonalTripotentDecomposition M (k * n) fun x => f x ^ n :=
  ⟨(intertwining_condition D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem differential_height_coordinate {ι : Type} {θ : complex_coordinate_condition D.n ℝ → ι → ℂ} (w : RationalBoxApproximation.DifferentialHeightData D M θ k) (i : ι) : D.OrthogonalTripotentDecomposition M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem generated_le_of_subset (h : k ∣ M) : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem analytic_at_eval_two_witt_period {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem eval_map_smul_of_homogeneous {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem analytic_on_ball_of_pullback (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.affine_pullback_mem) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem exists_analytic_disk (analytic_condition_of_extension : zero_free_polydisc_criterion) {E : DifferentialGeneratingSystem s D} {y Z} (h : ZeroFreePolydisc s E 0 y) (l : BranchedFiberData s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(analytic_condition_of_extension D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((analytic_condition_of_extension D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem paired_bounds_base_change {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : Com_101 s t B ψ Z)
    (σ : ℂ →+* ℂ) : Com_101 s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := induced_homology_map a (PowerSeries.map σ)
    rw [Matrix.map_mul, (g_of_lefschetz_and_symmetric_operators (s := s) PowerSeries.C).map_exp_sub_of_intertwines] at this
    simpa [Function.comp_def] using this
  · rw [← map_matrix_ad]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem coordinate_derivative_of_simple_root {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → analytic_on_complex_ball} {a a' : analytic_on_complex_ball}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom exists_uniform_bound_of_small_sq_integral r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (exists_uniform_bound_of_small_sq_integral.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom exists_uniform_bound_of_small_sq_integral r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [taylor_map_const]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (exists_uniform_bound_of_small_sq_integral.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (constant_coeff_eq_eval_zero a)).trans (o.symm.trans (constant_coeff_eq_eval_zero a').symm))))) ?_
  · rw [t, (invariant_pair_iterate_eq (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (invariant_pair_iterate_eq (b := 0)).2 (h'.mono fun z ⟨v, c, shifted_commutator_sandwich_eq_zero, mul_106, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, mul_106, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [shifted_commutator_sandwich_eq_zero]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (constant_coeff_eq_eval_zero _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem intermediate_field_of_integer_exponents (analytic_condition_of_extension : zero_free_polydisc_criterion) (eventually_exists_separating_form : analytic_growth_condition) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (m0 : fib_100.integer_exponent_data) : branched_fiber_eventual_transport := by
  intro D PeriodGrowthBounds s K N g x y E σ u M S Z w w' complexity_select_option M0 lie_word_functional_list h variable_degree_and_coeff_le sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := polynomial_condition_of_analytic_family analytic_condition_of_extension D PeriodGrowthBounds s K N g x y E _ w h l
  obtain ⟨ψ', evr_100, blm_100, def_100, t'⟩ := polynomial_condition_of_analytic_family analytic_condition_of_extension D PeriodGrowthBounds s K N g x y E _ w' h l'
  obtain rfl := analytic_polynomial_criterion_holds D PeriodGrowthBounds s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((variable_degree_and_coeff_le r).trans (evr_100 r).symm))
    (fun c => by simp [a2, blm_100, variable_degree_and_coeff_le]) (paired_bounds_base_change a3 σ) def_100
  obtain ⟨wei_121, ε, e0, b⟩ := exists_analytic_disk analytic_condition_of_extension (zero_free_of_series_evaluation h) l
  obtain ⟨h_le_5032, ε', h_loc_5979, b'⟩ := exists_analytic_disk analytic_condition_of_extension (zero_free_of_series_evaluation h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have h_ne_zero_1152 := Metric.mem_ball_self (x := (0 : ℂ)) h_loc_5979
  have B := (PeriodGrowthBounds.base M M0 lie_word_functional_list).1
  obtain ⟨k, wt⟩ : ∃ k, RationalBoxApproximation.DifferentialHeightData D 3 (PeriodGrowthBounds.θ 3) k := (PeriodGrowthBounds.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨com_109, full⟩⟩ := B.full
  · exact absurd com_109 (lt_irrefl 0)
  have θ : D.OrthogonalTripotentDecomposition M k fun x => PeriodGrowthBounds.θ 3 x g.i := ⟨(differential_height_coordinate wt _).1, fun γ c => (differential_height_coordinate wt _).2 γ (generated_le_of_subset lie_word_functional_list c)⟩
  obtain ⟨A, -, li⟩ := PeriodGrowthBounds.lin M σ y y u M0 lie_word_functional_list mk
  have exists_ring_maps_with_nilpotent_images : ∀ x x', PeriodGrowthBounds.conjugate_orbit_condition σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ PeriodGrowthBounds.θ M x') (map σ Q) = c ^ n * σ (eval (PeriodGrowthBounds.θ M x) Q)) ∧ (PeriodGrowthBounds.θ 3 x' g.i ≠ 0 → PeriodGrowthBounds.θ 3 x g.i ≠ 0) ∧
      ∀ j, SiegelGeometry.F.exists_intermediate_field_with_indep_generators (PeriodGrowthBounds.θ 3) g.i x' j = σ (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (PeriodGrowthBounds.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (PeriodGrowthBounds.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (PeriodGrowthBounds.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact eval_map_smul_of_homogeneous o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [SiegelGeometry.F.exists_intermediate_field_with_indep_generators, e, mul_div_mul_left _ _ n]⟩
  have ana_103 := analytic_at_eval_two_witt_period (F := fun z => PeriodGrowthBounds.θ M (w' z)) (fun j => analytic_on_ball_of_pullback b' (B.integral_of_derivation_valuation_bounds j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (fib_100.graded_matrix_ring PeriodGrowthBounds) σ y y u mk).1
  choose! β hβ using fun x' m => (((PeriodGrowthBounds.lin M _ _ _ _ M0 lie_word_functional_list mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : PeriodGrowthBounds.conjugate_orbit_condition σ u M x x')
  have n := (theta_frame_representative_formula h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ PeriodGrowthBounds.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((analytic_on_ball_of_pullback b θ.1 0 z0).continuousAt.eventually_ne (wei_121 ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, PeriodGrowthBounds.conjugate_orbit_condition σ u M (β (w' z)) (w' z) ∧ PeriodGrowthBounds.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((analytic_on_ball_of_pullback b' θ.1 0 h_ne_zero_1152).continuousAt.eventually_ne (h_le_5032 ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (exists_ring_maps_with_nilpotent_images _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have analytic_jet_coordinates : PeriodGrowthBounds.conjugate_orbit_condition σ u M y (w' 0) := ⟨u, h_le_5032.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (homogeneous_pullback_vanishing D M _ _ _ M0 lie_word_functional_list B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 h_loc_5979) fun z m => ⟨_, ⟨(exists_ring_maps_with_nilpotent_images _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := eventually_exists_separating_form D PeriodGrowthBounds k M ((e + 1) * j) _ g.i complexity_select_option wt M0 lie_word_functional_list
    (mul_comm k _ ▸ orthogonal_decomposition_pow ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (zero_free_of_series_evaluation h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have cont_diff_and_polynomial_of_linear_generators : ∀ G, D.OrthogonalTripotentDecomposition M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * PeriodGrowthBounds.θ 3 y g.i ^ (m' * e) = eval (PeriodGrowthBounds.θ M y) Q := fun G a => (full _ _).1 (by
    convert tripotent_decomposition_mul a (orthogonal_decomposition_pow θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := cont_diff_and_polynomial_of_linear_generators _ (orthogonal_decomposition_pow θ m')
  have key : ∀ i, ∃ a a' : analytic_on_complex_ball, (∀ z, ev z a = G i (w z) / PeriodGrowthBounds.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / PeriodGrowthBounds.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, eva_104, definable_exists_finite_coefficient_data⟩ := cont_diff_and_polynomial_of_linear_generators _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', PeriodGrowthBounds.conjugate_orbit_condition σ u M x x' → PeriodGrowthBounds.θ 3 x g.i ≠ 0 → eval (A *ᵥ PeriodGrowthBounds.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ PeriodGrowthBounds.θ M x') (map σ Q) / eval (A *ᵥ PeriodGrowthBounds.θ M x') (map σ Q₀) = σ (G i x / PeriodGrowthBounds.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := exists_ring_maps_with_nilpotent_images x x' a
      rw [d _ _ bracket_quadratic_form_le, d _ _ eva_104, ← definable_formula_exists_arrays x q, ← definable_exists_finite_coefficient_data x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (analytic_on_ball_of_pullback b (g2 i).1.1 0 z0).fun_div ((analytic_on_ball_of_pullback b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (wei_121 ▸ n :))
    have ha' := (ana_103 (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 h_ne_zero_1152).fun_div
      (ana_103 (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 h_ne_zero_1152) (val _ _ analytic_jet_coordinates n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, coordinate_derivative_of_simple_root (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (taylor_map_eq_of_differential (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (taylor_map_eq_of_differential (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (exists_ring_maps_with_nilpotent_images _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (exists_ring_maps_with_nilpotent_images _ _ k.1).1 k.2⟩, by subst wei_121; exact (val _ _ analytic_jet_coordinates n).2, by subst wei_121; exact r2]
  choose a a' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using key
  have := invariant_pair_iterate_eq.1 ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection true).symm.trans ((congrArg _ (invariant_pair_iterate_eq.2 (hS.mono fun z c => by
    rw [shifted_commutator_sandwich_eq_zero, shifted_commutator_sandwich_eq_zero, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection false)))
  obtain ⟨c, c0, d⟩ := (exists_ring_maps_with_nilpotent_images _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((ana_103 (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected h_ne_zero_1152 ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, mul_106 true, mul_106 false, v'] with z e1 e2 spe_100 ⟨finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := exists_ring_maps_with_nilpotent_images _ _ finite_prime_condition_of_max_valuation_diff
  rw [e2, spe_100, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ integral_polynomial_hypothesis_of_aux_conditions), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ integral_polynomial_hypothesis_of_aux_conditions)), map_zero, mul_zero]; rfl

end finite_scale_index.PadicLieComparison.M
