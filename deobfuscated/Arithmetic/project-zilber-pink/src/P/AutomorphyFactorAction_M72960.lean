import P.CompatibleLevelOperators_M65533
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.IsIntegralOfPrimeLocalTests_M22400
import P.PolynomialExpressionBoundMapOfMonomial_M96892
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.K
open Matrix Complex Filter Topology
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_eq_lift_add lift_mul_inv_and_inv_mul matrix_transform_mul_1 trace_ratio_one hom_intertwines_ad bijective_mul_vec_and_image_cover)
open analytic_on_complex_ball (differential_height_family_condition smooth_continuity_condition_2 local_parameter)
open analytic_on_complex_ball.P (intertwining_condition pull_differentiable_germ_iff mem_of_eq_on_domain automorphy_factor_mem automorphy_factor_one exists_bounded_polynomial_coefficients)
open holds_after_finite_extension (HomogeneousConePresentation)
open holds_after_finite_extension.AnalyticDifferentiation_5 (polynomial_expression_bound_map_of_monomials analytic_at_symmetric_coordinate differentiable_at_of_commutes_with_i)
variable {D : IsHypersurfacePresentation} {g : transform_compatible D.n ℝ} {f : differential_generation_condition D} {y : complex_coordinate_condition D.n ℝ} {k M : ℕ} {γ : matrix_transformation_group D.n}

theorem differentiable_on_chart_action (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (c : HomogeneousConePresentation D) (h : differential_height_family_condition D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v wed_100 => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((polynomial_expression_bound_map_of_monomials (l.restrictScalars ℝ) _).comp (analytic_at_symmetric_coordinate hc ce exists_bounded_polynomial_coefficients h)).differentiableAt
  have n := c.op.1.mem_nhds wed_100
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (m v wed_100)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.ana_103.1 v wed_100).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v wed_100)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.ana_103.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have spe_100 : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (differentiable_at_of_commutes_with_i d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [spe_100, c.cr v wed_100, c.cr _ m1, spe_100, dot_product_singleton_words, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem affine_pullback_mem_mul_vec (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (c : HomogeneousConePresentation D) (h : differential_height_family_condition D g) (m : f ∈ D.affine_pullback_mem) :
    (fun y => f (g *ᵥ y)) ∈ D.affine_pullback_mem := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (wed_100 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v wed_100).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c).1 a).comp (differentiable_on_chart_action hc ce c h) fun v wed_100 => (mm v wed_100).1).congr
    fun v wed_100 => congrArg f (mm v wed_100).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem differentiable_germ_of_uniformization (c : HomogeneousConePresentation D) (h : ∀ y ∈ D.X, analytic_at_point D f y) : D.DifferentiablePointGerm f := (pull_differentiable_germ_iff c).2 fun v wed_100 => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v wed_100).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v wed_100 => by
    rw [← (c.bij.2 _ (c.bij.1 v wed_100).1).2.2, (c.bij.1 v wed_100).2]
  rw [e v wed_100] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.ana_103.1.continuousOn v wed_100).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) wed_100

theorem height_estimate_transform (γ : matrix_transformation_group D.n) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f = height_estimate_of_quartic_duplication D (exists_congruent_lift_of_small_coordinates ℝ γ) k f :=
  funext fun y => congrArg (f (arithmeticAction_1 γ y) / D.automorphy_factor_pow_ne_zero_and_continuous · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem finite_family_of_ordered_iso {g : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D g) : differential_height_family_condition D (exists_positive_trace_ratio g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijective_mul_vec_and_image_cover h).1.2), hom_intertwines_ad h.2.2⟩, h.2.2.2⟩

theorem trace_ratio_mul_inverse {g : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D g) : exists_positive_trace_ratio g * exists_positive_trace_ratio g⁻¹ = 1 :=
  (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio (mul_nonsing_inv g (Ne.isUnit fun z => (finite_family_of_ordered_iso h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans trace_ratio_one)

theorem den {n : ℕ} (A : transform_compatible n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • exists_positive_trace_ratio A := Matrix.ext fun i j => by
  simpa [exists_positive_trace_ratio, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem exists_theta_addition_numerator {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : smooth_continuity_condition_2)
include cn
theorem automorphy_factor_action (h : differential_height_family_condition D g) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.automorphy_factor_pow_ne_zero_and_continuous (G * g.map ofReal) y = D.automorphy_factor_pow_ne_zero_and_continuous G (g *ᵥ y) * D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y :=
  ((cn D).1 _ (analytic_on_complex_ball.G.differential_height_family_condition.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem weight_action_mul (g' : transform_compatible D.n ℝ) (h : differential_height_family_condition D g) (hy : y ∈ D.X) : height_estimate_of_quartic_duplication D g k (height_estimate_of_quartic_duplication D g' k f) y = height_estimate_of_quartic_duplication D (g' * g) k f y := by
  unfold height_estimate_of_quartic_duplication
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (automorphy_factor_action cn h hy).2]
  exact congrArg (_ / D.automorphy_factor_pow_ne_zero_and_continuous · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem variable_sub_one_mem (hy : y ∈ D.X) : height_estimate_of_quartic_duplication D 1 k f y = f y := by
  unfold height_estimate_of_quartic_duplication
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, automorphy_factor_one cn hy, one_pow, div_one]

theorem automorphic_transform_mem (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (c : HomogeneousConePresentation D) (h : differential_height_family_condition D g) (m : f ∈ D.affine_pullback_mem) : height_estimate_of_quartic_duplication D g k f ∈ D.affine_pullback_mem :=
  mem_of_eq_on_domain (affine_pullback_mem_mul_vec hc ce c h ((intertwining_condition D).mul_mem m ((intertwining_condition D).pow_mem (automorphy_factor_mem cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (automorphy_factor_action cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from analytic_on_complex_ball.G.continuous_at_period_matrix (nonsing_inv_mul g h.1.1), automorphy_factor_one cn hy] at e
    unfold height_estimate_of_quartic_duplication
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem lift_satisfies_family_condition (h : γ ∈ D.norm_kronecker_eq_mul M) : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ) := (cn D).2.2.1 γ (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level h)

theorem pullback_pullback_apply (β : matrix_transformation_group D.n) (h : γ ∈ D.norm_kronecker_eq_mul M) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (β * γ) k f y := by
  rw [height_estimate_transform, height_estimate_transform, height_estimate_transform, weight_action_mul cn _ (lift_satisfies_family_condition cn h) hy, lift_mul_eq_lift_add]

theorem transformation_condition_of_mem (h : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ)) : real_matrix_condition D.L D.y₀ γ :=
  have mp : ∀ y : complex_coordinate_condition D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.CanonicalHeights_1) {g : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.norm_kronecker_eq_mul (M * d), ∃ β' ∈ D.norm_kronecker_eq_mul M,
    exists_congruent_lift_of_small_coordinates ℝ β' * exists_positive_trace_ratio g = exists_positive_trace_ratio g * exists_congruent_lift_of_small_coordinates ℝ β := by
  have u := trace_ratio_mul_inverse h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.norm_kronecker_eq_mul (M * (g.den * g⁻¹.den)), ∃ T : transform_compatible D.n ℤ, ConjugatePeriodLattice M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = exists_positive_trace_ratio g * exists_congruent_lift_of_small_coordinates ℝ β * exists_positive_trace_ratio g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show exists_congruent_lift_of_small_coordinates ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, matrix_submodule_bound_combined⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, matrix_submodule_bound_combined, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (exists_positive_trace_ratio g⁻¹), u', one_mul, ← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ β), (lift_mul_inv_and_inv_mul β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨transformation_condition_of_mem cn ((congrArg (differential_height_family_condition D) t2).mpr (analytic_on_complex_ball.G.differential_height_family_condition.mul (analytic_on_complex_ball.G.differential_height_family_condition.mul
    (finite_family_of_ordered_iso h) (lift_satisfies_family_condition cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (finite_family_of_ordered_iso h)).1))), t1⟩,
    (congrArg (· * exists_positive_trace_ratio g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end finite_scale_index.analytic_matrix_data.K
