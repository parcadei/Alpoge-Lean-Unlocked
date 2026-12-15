import P.IntegralFieldRealization_M64320
import P.ContDiffAtSmulFderivApply_M33808

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.polynomial_map_differential_condition
open finite_scale_index MvPolynomial Function Finset Filter Topology finite_scale_index.analytic_on_complex_ball.P finite_scale_index.polynomial_differential_condition_15.K
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {κ μ : Type} [Fintype κ] [Fintype μ] {N j : ℕ}
theorem norm_leading_coeff_mul_le {l : Fin N → ℂ} {C : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 2 * N → ‖∏ q, (z - l q)‖ ≤ C) (q : Fin N) : ‖l q‖ ≤ C + 2 * N := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), ∀ p, 1 ≤ ‖2 * (i.1 : ℂ) - l p‖ := by
    by_contra! n
    choose f hf using n
    obtain ⟨i, i', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have a := norm_sub_le (2 * (i.1 : ℂ) - l (f i)) (2 * (i'.1 : ℂ) - l (f i'))
    have b := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (z := (i.1 - i'.1 : ℤ)) (by have := Fin.val_ne_of_ne ne; omega))
    rw [Int.cast_one, Int.cast_abs] at b
    rw [show 2 * (i.1 : ℂ) - l (f i) - (2 * (i'.1 : ℂ) - l (f i')) = 2 * ((i.1 - i'.1 : ℤ) : ℂ) by rw [e]; push_cast; ring, norm_mul,
      Complex.norm_intCast, Complex.norm_ofNat] at a
    linarith [hf i, hf i']
  have z : ‖2 * (i.1 : ℂ)‖ ≤ 2 * N := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_of_lt_succ i.2)) two_pos.le
  have a := h _ z
  rw [← mul_prod_erase _ _ (mem_univ q), norm_mul, norm_prod] at a
  have b := (le_mul_of_one_le_right (norm_nonneg _) (prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun p _ => hi p)).trans a
  have c := norm_sub_le (2 * (i.1 : ℂ)) (2 * (i.1 : ℂ) - l q)
  rw [sub_sub_cancel] at c
  linarith
theorem scaled_span_pow_mul_mem (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (N j : ℕ) :
    ∃ C : ℝ, ∀ x (u : Fin N → μ → ℂ), x ≠ 0 → bilinear_indexed_matrix Φ j x u → ‖u‖ ≤ C * ‖x‖ ^ j := by
  classical
  obtain ⟨C, h⟩ := ((isCompact_closedBall (0 : κ → ℂ) 1).prod (isCompact_closedBall (0 : ℂ) (2 * N))).exists_bound_of_continuousOn
    (f := fun p a => ev Φ p.1 p.2 (Pi.single a 1)) (continuous_pi fun a => (continuous_eval Φ).comp (continuous_pi
      (Sum.rec (fun i => (continuous_apply i).comp continuous_fst) (Option.rec continuous_snd fun _ => continuous_const)))).continuousOn
  refine ⟨|C| + 2 * N, fun x u n p => ?_⟩
  have n0 := norm_pos_iff.2 n
  have e : ‖(‖x‖ : ℂ)⁻¹‖ = ‖x‖⁻¹ := by simp
  replace p := p (‖x‖ : ℂ)⁻¹ (by simpa using n)
  have : ‖(‖x‖ : ℂ)⁻¹ ^ j • u‖ ≤ |C| + 2 * N := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => norm_leading_coeff_mul_le (l := fun q => ((‖x‖ : ℂ)⁻¹ ^ j • u) q a) (fun z m => by
      have := p z (Pi.single a 1)
      simp only [single_one_dotProduct] at this
      rw [← this]
      exact (norm_le_pi_norm (fun a => ev Φ _ z (Pi.single a 1)) a).trans ((h (_, z) ⟨mem_closedBall_zero_iff.2 (by
        rw [norm_smul, e, inv_mul_cancel₀ n0.ne']), mem_closedBall_zero_iff.2 m⟩).trans (le_abs_self C))) q
  rwa [norm_smul, norm_pow, e, inv_pow, inv_mul_le_iff₀' (pow_pos n0 j)] at this
theorem dyadic_quadratic_valuation_bound {D : IsHypersurfacePresentation} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, (θ · i) ∈ D.affine_pullback_mem) {f : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) {C : ℝ}
    (b : ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖θ y‖ ^ j) : f ∈ D.affine_pullback_mem := by
  choose c k p using fun i => (h i).2
  refine ⟨a, |C| * (∑ i, |c i|) ^ j, (∑ i, k i) * j, fun y m => (b y m).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (p i y m).trans ?_) j) (by positivity) (abs_nonneg C)
  exact mul_le_mul ((le_abs_self _).trans (single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (mem_univ i)))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)))
    (by positivity) (by positivity)

theorem polynomial_condition_of_generators (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (loc : signed_level_compact_cover_criterion) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (mon : lattice_pair_integral_polynomial_condition) : polynomial_valuation_test_1 :=
    fun D M k κ μ _ _ θ j N Φ exists_valuation_comparison_family h => by
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  have p1 : ∀ {x} {u : Fin N → μ → ℂ}, bilinear_indexed_matrix Φ j x u → IntegralFieldRealization Φ x u := fun h => by simpa using h 1 one_ne_zero
  have key : ∀ y ∈ D.X, ∀ u : Fin N → μ → ℂ, IntegralFieldRealization Φ (θ y) u → Injective u ∧ bilinear_indexed_matrix Φ j (θ y) u := fun y m u a => by
    obtain ⟨u₀, i, p⟩ := (h y m).2
    obtain ⟨e, rfl⟩ := (((aev_100 _ _ _ _ _ _ (p1 p)).2.1 i).2 _).1 a
    exact ⟨i.comp e.injective, fun s s0 t₀ t => (p s s0 t₀ t).trans (Equiv.prod_comp e fun q => t₀ - t ⬝ᵥ (s ^ j • u₀) q).symm⟩
  obtain ⟨g, g1, g2⟩ := mon _ (Fin N × μ) (Equiv.Perm (Fin N)) _ (fun v => {z | IntegralFieldRealization Φ (θ (polynomial_differential_condition_15.field_range_le_of_ratios_generate D β v)) (curry z)}) c.op c.commuting_span_involution_bound fun w m => by
    obtain ⟨u₀, i, p⟩ := (h _ (c.mem w m).1).2
    obtain ⟨u, a, rfl, b⟩ := loc _ κ μ N Φ (fun v => θ (polynomial_differential_condition_15.field_range_le_of_ratios_generate D β v)) w u₀ (analyticAt_pi_iff.2 fun i => c.ana_103 (exists_valuation_comparison_family i).1.1 w m) (p1 p) i
      ((c.op.eventually_mem m).mono fun v m => (h _ (c.mem v m).1).2.imp fun _ a => p1 a.2)
    refine ⟨fun e v z => u v (e z.1) z.2, fun e => analyticAt_pi_iff.2 fun z => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a _) _,
      fun e e' q => Equiv.ext fun t => i (funext fun s => congrFun q (t, s)), ?_⟩
    filter_upwards [b, c.op.mem_nhds m] with v b m
    exact Set.ext fun z => (((aev_100 _ _ _ _ _ _ b).2.1 (key _ (c.mem v m).1 _ b).1).2 _).trans (exists_congr fun e =>
      ⟨fun q => funext fun t => (congrFun (congrFun q t.1) t.2).symm, fun q => funext fun t => funext fun s => (congrFun q (t, s)).symm⟩)
  obtain ⟨u, hu⟩ : ∃ u : complex_coordinate_condition D.n ℝ → Fin N → μ → ℂ, ∀ y, u y = curry (g (cd y)) := ⟨_, fun _ => rfl⟩
  have ho : ∀ q a, D.DifferentiablePointGerm (u · q a) := fun q a => c.integral_of_derivation_valuation_bounds.2 (DifferentiableOn.congr (f := fun v => g v (q, a))
    (fun v m => (analyticAt_pi_iff.1 (g1 v m) _).differentiableAt.differentiableWithinAt) fun v m => by rw [hu, (c.mem v m).2]; rfl)
  have normalized_coordinate_ratio : ∀ y ∈ D.X, Injective (u y) ∧ bilinear_indexed_matrix Φ j (θ y) (u y) := fun y m => key y m _ <| by
    have := g2 _ (c.inv y m).1
    rwa [Set.mem_setOf, (c.inv y m).2, ← hu] at this
  clear hu g1 g2
  obtain ⟨C, hC⟩ := scaled_span_pow_mul_mem Φ N j
  have norm_sq_mul_pow_le_sum_of_squares := fun y m => hC _ _ (h y m).1 (normalized_coordinate_ratio y m).2
  have local_congruence_of_intertwining : ∀ q a, (u · q a) ∈ D.affine_pullback_mem := fun q a => dyadic_quadratic_valuation_bound (fun i => (exists_valuation_comparison_family i).1) (ho q a) fun y m =>
    ((norm_le_pi_norm _ a).trans (norm_le_pi_norm _ q)).trans (norm_sq_mul_pow_le_sum_of_squares y m)
  refine ⟨u, ⟨local_congruence_of_intertwining, fun γ i => ?_⟩, fun y m => (normalized_coordinate_ratio y m).1, fun y m => (normalized_coordinate_ratio y m).2, C, norm_sq_mul_pow_le_sum_of_squares⟩
  have z := fun y m => (valuation_subring_coordinate_criterion cn (y := y) (admissible_of_mem_level i) m).1
  obtain ⟨y₀, m₀, eq_of_power_products_eq⟩ := c.eq_of_power_products_eq (fun (p : Fin N × Fin N × μ) y => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) (u · p.1 p.2.2) y - u y p.2.1 p.2.2) fun p =>
    (period_comparison_family D).sub_mem (((h_loc_2298 D).2.2 γ _ _ (admissible_of_mem_level i)).1 (local_congruence_of_intertwining _ _)).1 (ho _ _)
  have a := p1 (normalized_coordinate_ratio _ (matrix_action_mem_of_maps_le (admissible_of_mem_level i) m₀)).2
  rw [show θ (arithmeticAction_1 γ y₀) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y₀ ^ k • θ y₀ from funext fun t => (exists_valuation_comparison_family t).2 γ i y₀ m₀] at a
  obtain ⟨e, q⟩ := (((aev_100 _ _ _ _ _ _ ((normalized_coordinate_ratio y₀ m₀).2 _ (pow_ne_zero k (z y₀ m₀)))).2.1
    ((smul_right_injective _ (pow_ne_zero j (pow_ne_zero k (z y₀ m₀)))).comp (normalized_coordinate_ratio y₀ m₀).1)).2 _).1 a
  rw [← pow_mul] at q
  exact ⟨e, fun t y m => funext fun s => ((div_eq_iff (pow_ne_zero _ (z y m))).1 (sub_eq_zero.1 (eq_of_power_products_eq (t, e t, s) (sub_eq_zero.2
    ((div_eq_iff (pow_ne_zero _ (z y₀ m₀))).2 ((congrFun (congrFun q t) s).trans (mul_comm _ _)))) y m))).trans (mul_comm _ _)⟩

end PolynomialMethods.PolynomialSpan_4.polynomial_map_differential_condition
