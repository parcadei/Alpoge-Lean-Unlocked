import P.FinitePlaceApproximation_M54926
import P.ExistsChartForParameterFiber_M85863
import P.AnalyticPolynomialConditionOfSpecialLi_M52653

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K Filter Topology
open multivariate_polynomial_analytic_hypothesis (CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq Ari_100)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}

theorem branched_fiber_smul {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {Z w} (h : BranchedFiberData s E Z w) (c : ℂ) : BranchedFiberData s E (c • Z) fun z => w (z * c) :=
  ⟨cont_diff_at_transformed_operator h.1 c, (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually h.2).mono fun z a => by rwa [smul_smul]⟩
theorem exists_branched_fiber_of_cube_zero (ln : zero_free_polydisc_criterion) {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {Z y} (a : ZeroFreePolydisc s E 0 y) (h : ad s.H.L ℂ Z ^ 3 = 0) : ∃ w, BranchedFiberData s E Z w :=
  ((ln D s E y a).2.2.2.2 Z h).1
theorem branched_fiber_sub_is_big_o (ln : zero_free_polydisc_criterion) {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {Z w y} (a : ZeroFreePolydisc s E 0 y) (h : BranchedFiberData s E Z w) : (fun z => w z - y) =O[𝓝 0] fun z => z :=
  (((ln D s E y a).2.2.2.2 Z h.1).2 w h).2
theorem branched_fiber_tendsto (ln : zero_free_polydisc_criterion) {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {Z w y} (a : ZeroFreePolydisc s E 0 y) (h : BranchedFiberData s E Z w) : Tendsto w (𝓝 0) (𝓝[D.X] y) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((branched_fiber_sub_is_big_o ln a h).trans_tendsto tendsto_id),
    h.2.mono fun _ => And.left⟩
theorem vanishes_of_eventually_zero (ln : zero_free_polydisc_criterion) (ho : RationalBoxApproximation.analytic_differential_condition_7) {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {Z w y} (a : ZeroFreePolydisc s E 0 y) (h : BranchedFiberData s E Z w) :
    ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.X ∧ ∀ f, D.DifferentiablePointGerm f → (∀ᶠ z in 𝓝 (0 : ℂ), f (w z) = 0) → f (w z) = 0 := by
  obtain ⟨r, tendsto_inv_pow_at_top_zero, k⟩ := Metric.eventually_nhds_iff_ball.1
    ((((ln D s E y a).2.2.2.2 Z h.1).2 w h).1.eventually_analyticAt.and h.2)
  refine eventually_of_mem (Metric.ball_mem_nhds 0 tendsto_inv_pow_at_top_zero) fun z m => ⟨(k z m).2.1, fun f o b => ?_⟩
  obtain ⟨φ, c, e⟩ := ((ho D).2.1 f o).2.1
  exact (AnalyticOnNhd.congr Metric.isOpen_ball (g := fun z => f (w z)) (fun z m => (c _ ⟨_, (k z m).2.1, rfl⟩).comp_of_eq (k z m).1 rfl)
    fun z m =>
    (e _ (k z m).2.1).symm).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self tendsto_inv_pow_at_top_zero) b m
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem vanishing_bound_eq_normalized_valuation {i κ f y} (c : integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y) : hom_100 C e.v κ f y = e.v.ν (f y / C.θ 3 y i ^ κ) := by
  obtain ⟨-, l, q⟩ := coordinate_bound_pos_and_attained (C := C) e.v c.1
  rw [hom_100, map_div₀, map_pow, (q.trans_le ((div_le_one (e.v.ν.pos c.2.1)).1 ((map_div₀ e.v.ν _ _).symm.trans_le
    ((e.valuation_le_pow_of_mem_pow _).1 (c.2.2.1 l))))).antisymm (theta_value_le_factorial_bound e.v y i)]
theorem weighted_irreducibility_bounds_smul {B : ℕ} {Z} (h : WeightedIrreducibilityBounds e B Z) (a : e.w.V) : WeightedIrreducibilityBounds e B (a.1 • Z) := ⟨cont_diff_at_transformed_operator (s := e.toHomogeneousMonomialCircuit) h.1 _, fun i =>
  (map_mul _ _ _).trans_le ((mul_le_of_le_one_left (e.v.ν.nonneg _) (sqrt_error_le_log_bound a)).trans (h.2 i))⟩
theorem exists_rescaled_weighted_bound {B j : ℕ} {Z} (h : WeightedIrreducibilityBounds e (B + j) Z) : ∃ Z₀, WeightedIrreducibilityBounds e B Z₀ ∧ Z = (p : ℂ) ^ j • Z₀ :=
  ⟨((p : ℂ) ^ j)⁻¹ • Z, ⟨cont_diff_at_transformed_operator (s := e.toHomogeneousMonomialCircuit) h.1 _, fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, e.v.hp.2, inv_mul_le_iff₀' (pow_pos (inv_pos.2
      (Nat.cast_pos.2 prod_vars_is_homogeneous.pos)) j), ← pow_add]
    exact h.2 i⟩, (smul_inv_smul₀ (pow_ne_zero j (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) Z).symm⟩

theorem exists_nonzero_unit_weight_parametrization (ho : RationalBoxApproximation.analytic_differential_condition_7) : analytic_polynomial_growth_condition := fun red ln galois_valuation_estimate witt_period_evaluation pos exists_etale_chart_auxiliary li nb D C g complexity_select_option => by
  obtain ⟨c₁, h, red⟩ := red D C g complexity_select_option
  obtain ⟨c₂, -, pos⟩ := pos D C g complexity_select_option
  obtain ⟨c₃, -, exists_etale_chart_auxiliary⟩ := exists_etale_chart_auxiliary D C g complexity_select_option
  obtain ⟨c₄, -, li⟩ := li D C g complexity_select_option
  obtain ⟨h_loc_8047, -, nb⟩ := nb D C g complexity_select_option
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' eval_sum_eq_zero_map g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.frobenius_constant_coeff_compatibility
  obtain ⟨i, f₀, cd, -⟩ := e.integral_matrix_bound_data.fn 3 Δ.c a0.1
  replace exists_etale_chart_auxiliary := exists_etale_chart_auxiliary p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, spe_100⟩ := witt_period_evaluation p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 prod_vars_is_homogeneous.pos
  have tendsto_inv_pow_at_top_zero := (inv_pos.2 p0).trans_le r
  have mem_span_variables_of_constant_coeff_zero : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have matrix_submodule_bound_combined : ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, wit_100 e.H e.μ Λ Z → WeightedIrreducibilityBounds e B Z → AlgebraicCoordinateData U g Z Q →
      LieRepresentationData M k Q x F → hom_100 C e.v κ f x ≤ p ^ (-A)) → ∀ U' eval_sum_eq_zero_map g' y' E', Δ.power_series_evaluation_condition ρ U' eval_sum_eq_zero_map g' → LieRepresentationData M k U' y' E' →
        hom_100 C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B constantZero_1 h U' eval_sum_eq_zero_map g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := exists_etale_chart_auxiliary κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.power_series_evaluation_condition ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → LieRepresentationData M k Q x F → hom_100 C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [vanishing_bound_eq_normalized_valuation this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 eval_sum_eq_zero_map u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (spe_100 G w w' A ρ B constantZero_1 ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      constantZero_1.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.nonarchimedean_sum_le_one_mul _ _)).trans (max_le
        (mem_span_variables_of_constant_coeff_zero w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (mem_span_variables_of_constant_coeff_zero w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) constantZero_1
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [mem_span_variables_of_constant_coeff_zero, mem_span_variables_of_constant_coeff_zero]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have zero_free_polydisc_iff_ring_bifiltration := (p2 U g (nb U ev g u).1).1 M k y E a
  have exists_rational_intertwiner_of_weight_vanishing := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.integral_of_derivation_valuation_bounds i).1).1
  have t1 : ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → ∀ n : ℕ, (∀ Z w, wit_100 e.H e.μ Λ Z → BranchedFiberData e.toHomogeneousMonomialCircuit (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' eval_sum_eq_zero_map g' y' E', Δ.power_series_evaluation_condition ρ U' eval_sum_eq_zero_map g' → LieRepresentationData M k U' y' E' →
        hom_100 C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' eval_sum_eq_zero_map g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow tendsto_inv_pow_at_top_zero.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (matrix_submodule_bound_combined κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' eval_sum_eq_zero_map g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := exists_rescaled_weighted_bound s
    obtain ⟨w, t⟩ := exists_branched_fiber_of_cube_zero ln zero_free_polydisc_iff_ring_bifiltration s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, wed_100⟩ := exists_power_series_eval_prime_pow witt_period_evaluation e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (coeff_eq_zero_of_is_big_o s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)) z)) t).mul (((((exists_rational_intertwiner_of_weight_vanishing i y ch.1).tendsto.comp (branched_fiber_tendsto ln zero_free_polydisc_iff_ring_bifiltration t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (wed_100 ▸ q) d
    rw [vanishing_bound_eq_normalized_valuation this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← wed_100, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (sqrt_error_le_log_bound (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (branched_fiber_tendsto ln zero_free_polydisc_iff_ring_bifiltration t)).trans ((branched_fiber_sub_is_big_o ln zero_free_polydisc_iff_ring_bifiltration t).norm_norm.pow n)) U' eval_sum_eq_zero_map g' y' E' u' a',
      fun A B constantZero_1 h => matrix_submodule_bound_combined κ f b A B constantZero_1 h U' eval_sum_eq_zero_map g' y' E' u' a'⟩⟩
  have affine_lie_morphism_of_torsion_fixed := (nb U' eval_sum_eq_zero_map g' u').1
  have exists_local_orthogonal_decomposition := (p2 U' g' affine_lie_morphism_of_torsion_fixed).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (vanishes_of_eventually_zero ln ho exists_local_orthogonal_decomposition t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, pair_eq_code_of_equality, f1⟩ := (galois_valuation_estimate D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := exists_prime_power_scaling e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : WeightedIrreducibilityBounds e 1 ((p : ℂ) ^ j • Z) := ⟨cont_diff_at_transformed_operator t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m affine_lie_morphism_of_torsion_fixed a' s (branched_fiber_smul t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := finite_place_approximation witt_period_evaluation fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' affine_lie_morphism_of_torsion_fixed).2 _ (weighted_irreducibility_bounds_smul s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' eval_sum_eq_zero_map g' u').2 r).1 _ Q (weighted_irreducibility_bounds_smul s (v .X)) q fun i z => (polynomial_subspace_smul_1 (polynomial_subspace_smul_1 l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one tendsto_inv_pow_at_top_zero.le u.2.2.2.1) fun j =>
      ((vanishing_bound_eq_normalized_valuation this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have eventually_eq_of_equal_invariants : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)
  exact pair_eq_code_of_equality (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((power_series_lift_zero s1).2 (map_zero _))).and (((exists_rational_intertwiner_of_weight_vanishing i y' ch.1).tendsto.comp (branched_fiber_tendsto ln exists_local_orthogonal_decomposition t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z eventually_eq_of_equal_invariants, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))

theorem weighted_bounds_mul_vec {B j : ℕ} {Z} {q : transform_compatible e.s.N ℂ} (h : WeightedIrreducibilityBounds e (B + j) Z) (a : Lie.ProductFieldAutomorphism e.H.L q) (b : ∀ i i', e.v.ν (q i i') ≤ p ^ j) :
    WeightedIrreducibilityBounds e B (q *ᵥ Z) := by
  obtain ⟨q', u⟩ := a.1.exists_right_inv
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 prod_vars_is_homogeneous.pos
  refine ⟨a.1.mul_left_eq_zero.1 (((SemiconjBy.pow_right (a.2 Z) 3).eq.symm.trans (by rw [h.1, mul_zero]))), fun i => ?_⟩
  obtain ⟨l, -, k⟩ := e.v.nonarchimedean_sum_le_one_mul.finset_image_add_of_nonempty (fun l => q i l * Z l) ⟨i, Finset.mem_univ i⟩
  refine k.trans ((map_mul _ _ _).trans_le ((mul_le_mul (b i l) (h.2 l) (e.v.ν.nonneg _) (by positivity)).trans_eq ?_))
  rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ p0.ne', one_pow, mul_one]
theorem eventually_le_of_submodule_le {B j : ℕ} {Z} (h : WeightedIrreducibilityBounds e (B + j) Z) : WeightedIrreducibilityBounds e B Z := ⟨h.1, fun i => (h.2 i).trans (pow_le_pow_of_le_one (by positivity)
  (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 prod_vars_is_homogeneous.pos)) (B.le_add_right j))⟩
theorem pri_108 : analytic_polynomial_extension_condition_2 := fun red _ pr pos nb sum_109 hk D C g complexity_select_option => by
  obtain ⟨c₁, h, red⟩ := red D C g complexity_select_option
  obtain ⟨c₂, -, pos⟩ := pos D C g complexity_select_option
  obtain ⟨c₃, -, nb⟩ := nb D C g complexity_select_option
  obtain ⟨c₄, -, sum_109⟩ := sum_109 D C g complexity_select_option
  obtain ⟨h_loc_8047, -, hk⟩ := hk D C g complexity_select_option
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_loc_8047), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ h_loc_2331
    g₁ g₂ g₃ g₄ y E y' E' m tendsto_inv_pow_at_top_zero hb u₁ finite_index_system_data u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace sum_109 := sum_109 p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 prod_vars_is_homogeneous.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 tendsto_inv_pow_at_top_zero
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : WittCoordinateLift e}, CompatibleValuationFamily P A → CompatibleValuationFamily P U → CompatibleValuationFamily A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 finite_index_system_data.1) finite_index_system_data.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, h_loc_8021, h_loc_8104, h_arg_8779⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, is_compatible_lie_extension, exists_symplectic_action_with_shift, psi_middle_block, psi_right_coordinate⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, h_loc_8021⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ finite_index_system_data).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := BoundedLieFiltration.siegel_arithmetic_action_mul (BoundedLieFiltration.eval_fixed_of_mem (valuation_transform_of_mem_group_1 finite_index_system_data.2.2.2.2.1)) (valuation_transform_of_mem_group_1 u₃.2.2.2.2.1)
  have homogeneous_relation_matrix : ∀ {k Q h x G}, AffineLieMorphism Q h → LieRepresentationData M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((sum_109 k' Λ P' Δ' _ U' v₃ g₃ x' G' A' h_loc_2331 g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ psi_middle_block).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := weighted_bounds_mul_vec s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (eventually_le_of_submodule_le (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ finite_index_system_data).2 ρ).1 _ Q (eventually_le_of_submodule_le (j := 1) s') t (mul_vec_mem_growth_locus q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, h_mem_1711, δ, h_le_8259, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ h_loc_8021.1
        h_loc_8104 h_arg_8779 (eventually_le_of_submodule_le s) s' t' t d' d
      have := ((sum_109 k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, ← action_iff_mul_action, ← action_iff_mul_action, ← Real.rpow_mul_natCast p0.le] at this
      exact (((psi_right_coordinate z' (homogeneous_relation_matrix (((p2 U' g₃ l₃).2 Z (eventually_le_of_submodule_le (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (mul_mem_finite_place_sum prod_vars_is_homogeneous h_loc_8021 h_le_8259 h_mem_1711)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, h_le_6287, h_le_977⟩ := (psi_right_coordinate y' (homogeneous_relation_matrix ((nb P' Δ').2 _ A' h_loc_2331 g₄ u₄).1 a₄)).2
  refine ⟨β, h_le_6287, le_of_pow_le_pow_left₀ is_compatible_lie_extension.ne' (by positivity) ((h_le_977.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_loc_8047)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul exists_symplectic_action_with_shift ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) prod_vars_is_homogeneous.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right prod_vars_is_homogeneous.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + h_loc_8047 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 is_compatible_lie_extension
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith

end finite_scale_index.PadicLieComparison.Q
