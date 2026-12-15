import P.FieldRangeLeOfRatiosGenerate_M20186
import P.RationalAdjointSpan_M57200
import P.ExistsChartForParameterFiber_M88500

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.P
open Matrix Complex Filter Topology Metric Sym_100.B
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation differential_continuity_condition_36)
variable {D : IsHypersurfacePresentation} {f f' : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {γ δ : matrix_transformation_group D.n}

theorem one_le_log_norm_discr_sum (y : complex_coordinate_condition D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem mem_of_eq_on_domain (h : f ∈ D.affine_pullback_mem) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.affine_pullback_mem :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem differentiable_germ_div_pow (h : D.DifferentiablePointGerm f) (h' : D.DifferentiablePointGerm f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.DifferentiablePointGerm fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem differentiable_germ_linear_combination_3 {ι : Type} {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, D.DifferentiablePointGerm (F i)) (s : Finset ι) : D.DifferentiablePointGerm fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def intertwining_condition : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := D.affine_pullback_mem
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_log_norm_discr_sum y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (one_le_log_norm_discr_sum y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def entrywise_intertwining_condition (F : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ intertwining_condition D
section
variable {F F' : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ}
theorem pointwise_sum_mem {ι : Type} (s : Finset ι) {u : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, u i ∈ intertwining_condition D) : (fun y => ∑ i ∈ s, u i y) ∈ intertwining_condition D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem entrywise_intertwining_condition.const (A : transform_compatible D.n ℂ) : entrywise_intertwining_condition fun _ => A := fun i j => (intertwining_condition D).algebraMap_mem (A i j)
theorem entrywise_intertwining_condition.add (h : entrywise_intertwining_condition F) (h' : entrywise_intertwining_condition F') : entrywise_intertwining_condition fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem entrywise_intertwining_condition.smul (h : entrywise_intertwining_condition F) (c : ℂ) : entrywise_intertwining_condition fun y => c • F y := fun i j => (intertwining_condition D).smul_mem (h i j) c
theorem entrywise_intertwining_condition.mul (h : entrywise_intertwining_condition F) (h' : entrywise_intertwining_condition F') : entrywise_intertwining_condition fun y => F y * F' y := fun i j =>
  pointwise_sum_mem Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem entrywise_intertwining_condition.det (h : entrywise_intertwining_condition F) : (fun y => (F y).det) ∈ intertwining_condition D := by
  simp only [det_apply']
  exact pointwise_sum_mem _ fun σ => mul_mem ((intertwining_condition D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem pull_differentiable_germ_iff (c : HomogeneousConePresentation D) : D.DifferentiablePointGerm f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v wed_100 => by
      rw [← (c.bij.2 _ (c.bij.1 v wed_100).1).2.2, (c.bij.1 v wed_100).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v wed_100 => ⟨_, (c.bij.1 v wed_100).1, e v wed_100⟩).congr
      fun v wed_100 => (b _ (c.bij.1 v wed_100).1).trans (congrArg φ (e v wed_100))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem continuous_on_directional_derivative (c : HomogeneousConePresentation D) (h : D.DifferentiablePointGerm f) : ContinuousOn f D.X :=
  ((((pull_differentiable_germ_iff c).1 h).continuousOn.comp c.ana_103.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem mab_100 (c : HomogeneousConePresentation D) {v : Fin c.N → ℂ} (wed_100 : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds wed_100)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.ana_103.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem differentiable_germ_of_uniform_limit (c : HomogeneousConePresentation D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, D.DifferentiablePointGerm (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.DifferentiablePointGerm f := (pull_differentiable_germ_iff c).2 fun v wed_100 => by
  obtain ⟨r, p, s, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := mab_100 c wed_100
  have t := ((u K shifted_commutator_sandwich_eq_zero mul_106).comp c.pt).mono ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have d := fun i => ((pull_differentiable_germ_iff c).1 (h i)).mono s
  exact (Sym_100.AnalyticDerivatives_1.analytic_at_of_separately_differentiable p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => Sym_100.AnalyticDerivatives_1.valuation_of_transcendence_basis hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => Sym_100.AnalyticDerivatives_1.exists_branched_fibers_and_pullback (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem matrix_action_mem_of_maps_le (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem matrix_mul_action_eq_comp_apply (γ δ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (γ * δ) y = arithmeticAction_1 γ (arithmeticAction_1 δ y) :=
  (congrArg (· *ᵥ y) (lift_mul_eq_lift_add γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem one_matrix_action (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group D.n) y = y := (congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)
theorem local_parameter_mul (γ δ : matrix_transformation_group D.n) : local_parameter D (γ * δ) = local_parameter D γ * local_parameter D δ := lift_mul_eq_lift_add γ δ
theorem arithmetic_pullback_mem (c : HomogeneousConePresentation D) (h : real_matrix_condition D.L D.y₀ γ) (m : f ∈ D.affine_pullback_mem) : (fun y => f (arithmeticAction_1 γ y)) ∈ D.affine_pullback_mem := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (wed_100 : v ∈ c.Ω) => c.bij.2 _ (matrix_action_mem_of_maps_le h (c.bij.1 v wed_100).1)
  obtain ⟨A, p, e⟩ := (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c).1 a).comp (c.integral_of_derivation_valuation_bounds γ h).differentiableOn fun v wed_100 => (mm v wed_100).1).congr
    fun v wed_100 => congrArg f (mm v wed_100).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (matrix_action_mem_of_maps_le h hy)).trans ?_⟩
  have : ‖arithmeticAction_1 γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : smooth_continuity_condition_2)
include cn
theorem analytic_condition_on_extension : entrywise_intertwining_condition (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : entrywise_intertwining_condition fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact pointwise_sum_mem _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((intertwining_condition D).algebraMap_mem _)
  have := ((entrywise_intertwining_condition.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem automorphy_factor_mem (g : transform_compatible D.n ℂ) : D.automorphy_factor_pow_ne_zero_and_continuous g ∈ D.affine_pullback_mem :=
  ((((entrywise_intertwining_condition.const _).mul (analytic_condition_on_extension cn)).mul (entrywise_intertwining_condition.const _)).add (entrywise_intertwining_condition.const _)).det
theorem valuation_subring_coordinate_criterion (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ≠ 0 ∧
    (∀ g, D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y = D.automorphy_factor_pow_ne_zero_and_continuous g (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y) ∧
      sum_100 D (arithmeticAction_1 γ y) * ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ ^ 2 = sum_100 D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (local_parameter_action_1 h).1 y hy _ ((local_parameter_action_1 h).2.2 y hy)
  rw [show (local_parameter D γ).map star = local_parameter D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (local_parameter_action_1 h).1.1] at c
  exact ⟨a, b, c⟩
theorem automorphy_factor_one (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem analytic_matrix_of_canonical_heights (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36) (lv : F.CanonicalHeights_1) : analytic_matrix_hypothesis := fun D => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have m : ∀ γ k f, real_matrix_condition D.L D.y₀ γ → f ∈ D.affine_pullback_mem → height_estimate_of_quartic_duplication D γ k f ∈ D.affine_pullback_mem := fun γ k f h m =>
    mem_of_eq_on_domain (arithmetic_pullback_mem c h ((intertwining_condition D).mul_mem m ((intertwining_condition D).pow_mem (automorphy_factor_mem cn (local_parameter D γ⁻¹)) k))) fun y hy => by
      have e := (valuation_subring_coordinate_criterion cn h hy).2.1 (local_parameter D γ⁻¹)
      rw [show local_parameter D γ⁻¹ * local_parameter D γ = 1 from (lift_mul_inv_and_inv_mul γ).2, automorphy_factor_one cn hy] at e
      rw [height_estimate_of_quartic_duplication, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨intertwining_condition D, fun _ => Iff.rfl⟩, automorphy_factor_mem cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (matrix_action_mem_of_maps_le h hy))⟩⟩⟩
  · obtain ⟨evr_100, blm_100⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ evr_100)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (blm_100 s r).mul_left _).mul_right _⟩) _ (matrix_action_mem_of_maps_le h hy)
    have e1 := (valuation_subring_coordinate_criterion cn h hy).2.1 (local_parameter D (γ * δ * γ⁻¹))
    rw [← local_parameter_mul, inv_mul_cancel_right, local_parameter_mul, (valuation_subring_coordinate_criterion cn evr_100 hy).2.1] at e1
    rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, matrix_mul_action_eq_comp_apply, ← local_parameter] at e
    rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, e, ← local_parameter, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (valuation_subring_coordinate_criterion cn h (matrix_action_mem_of_maps_le evr_100 hy)).1)
      (pow_ne_zero _ (valuation_subring_coordinate_criterion cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (valuation_subring_coordinate_criterion cn h hy).1
    rw [height_estimate_of_quartic_duplication, norm_div, norm_pow, ← (valuation_subring_coordinate_criterion cn h hy).2.2]
    field_simp
    ring

end finite_scale_index.analytic_on_complex_ball.P
