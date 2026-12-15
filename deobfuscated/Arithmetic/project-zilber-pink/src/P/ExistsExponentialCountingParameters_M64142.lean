import P.ExistsUniformResidueBound_M58449
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.IsIntegralOfPrimeLocalTests_M97647

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.P
open Matrix Complex Filter Topology Sym_100.B Sym_100.ContinuousMatrices_1 differential_continuity_condition.ClosedProjectiveEmbedding
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition analytic_matrix_condition_17 zilber_pink_height_bound_13)
open finite_scale_index.Lie (bounded_convex_lie_chart_laws)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation differential_continuity_condition_36)
variable {D : IsHypersurfacePresentation} {y y₁ : complex_coordinate_condition D.n ℝ} {M : ℕ}

theorem has_sum_congr {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem automorphism_of_congruent_lift {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : ProductFieldAutomorphism D (exists_congruent_lift_of_small_coordinates ℝ γ) := ⟨isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1, mul_ad_eq_ad_mul h⟩
theorem exists_arithmetic_entry_bound (hc : bounded_convex_lie_chart_laws) : ∃ C, 0 ≤ C ∧ ∀ γ, real_matrix_condition D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction_1 γ y‖)) := by
  obtain ⟨C, h⟩ := large_degree_power_bounds (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (exists_congruent_lift_of_small_coordinates ℝ γ * e) ⟨by rw [det_mul]; exact (automorphism_of_congruent_lift a).1.mul u, L.SurjectiveParabolicLieEndomorphism.mul (mul_ad_eq_ad_mul a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : transform_compatible D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (exists_congruent_lift_of_small_coordinates ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arithmeticAction_1]
  ring

theorem exists_embedding_transcendental_image (lv : F.CanonicalHeights_1) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.norm_kronecker_eq_mul M) (e : arithmeticAction_1 γ.1 y = y) : γ = 1 := by
  have a := form_matrix_transform (automorphism_of_congruent_lift (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : exists_congruent_lift_of_small_coordinates ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (lift_mul_inv_and_inv_mul γ.1).1, b] at a
  have z := invariant_subspace_isometry (field_range_le_of_ratios_generate hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem tsum_mem_affine_pullback (c : HomogeneousConePresentation D) {ι : Type} {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, D.DifferentiablePointGerm (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.affine_pullback_mem ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨differentiable_germ_of_uniform_limit c (l := atTop) (differentiable_germ_linear_combination_3 h) fun K shifted_commutator_sandwich_eq_zero mul_106 => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := mul_106.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (shifted_commutator_sandwich_eq_zero hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem continuous_on_relation_bound (ch : analytic_matrix_condition_17) : ContinuousOn (sum_100 D) D.X :=
  ((((continuous_matrix_bound _).comp ((continuous_coefficient_bound.comp negated_matrix_parameter_bound).matrix_mul negated_matrix_parameter_bound)).matrix_det.norm).comp_continuousOn ((ch D).1 _ exists_bounded_polynomial_coefficients).1).congr
    fun y _ => exists_nonzero_eval_factor y

variable (M y₁) in
def sec_103 (γ : D.norm_kronecker_eq_mul M) (y : complex_coordinate_condition D.n ℝ) : ℂ := D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y
def exists_bounded_conjugate_cocharacter (h : y₁ ∈ D.X) (y : complex_coordinate_condition D.n ℝ) : ℝ := √(sum_100 (norm_leading_coeff_mul_le h) y)
theorem cocharacter_bound_nonneg (h : y₁ ∈ D.X) (y : complex_coordinate_condition D.n ℝ) : 0 ≤ exists_bounded_conjugate_cocharacter h y := Real.sqrt_nonneg _
theorem section_series_div_factor_pow (H : D.norm_kronecker_eq_mul M → ℂ) (k : ℕ) : (∑' γ, H γ / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k) * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y ^ k =
    ∑' γ, H γ / sec_103 y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, sec_103, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure IrreducibleChartCriterion : Prop where
  cn : smooth_continuity_condition_2
  ch : analytic_matrix_condition_17
  weighted_projectors_mul_inverse : zilber_pink_height_bound_13
  hc : bounded_convex_lie_chart_laws
  matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36
  lv : F.CanonicalHeights_1
variable (H : IrreducibleChartCriterion) (h₁ : y₁ ∈ D.X)
include H
theorem IrreducibleChartCriterion.algebraic_adjoin_of_dimension_gap (γ : D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem automorphy_norm_mul_sq (hy : y ∈ D.X) : (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y‖ * exists_bounded_conjugate_cocharacter h₁ y) ^ 2 = sum_100 D y * sum_100 D y₁ := by
  rw [mul_pow, exists_bounded_conjugate_cocharacter, Real.sq_sqrt (show 0 ≤ sum_100 (norm_leading_coeff_mul_le h₁) y from norm_nonneg _), mul_comm, mul_comm (sum_100 D y)]
  exact local_bound_matrix_image H.ch H.weighted_projectors_mul_inverse h₁ hy
include h₁
theorem automorphy_factor_ne_zero_2 (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y ≠ 0 := fun z =>
  (mul_pos (inner_product_bound_pos_1 H.ch H.weighted_projectors_mul_inverse hy) (inner_product_bound_pos_1 H.ch H.weighted_projectors_mul_inverse h₁)).ne' (by rw [← automorphy_norm_mul_sq H h₁ hy, z]; simp)
theorem cocharacter_bound_lt_one_off_center (hy : y ∈ D.X) (ne : y ≠ y₁) : exists_bounded_conjugate_cocharacter h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← local_bound_matrix_image H.ch H.weighted_projectors_mul_inverse h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (automorphy_factor_ne_zero_2 H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem ceil_div_gap_vanishes : exists_bounded_conjugate_cocharacter h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (inner_product_bound_pos_1 H.ch H.weighted_projectors_mul_inverse h₁).ne')
  ((local_bound_matrix_image H.ch H.weighted_projectors_mul_inverse h₁ h₁).trans (by ring)))

theorem exists_exponential_counting_parameters : FiniteScaleParameters D.X (fun γ : D.norm_kronecker_eq_mul M => arithmeticAction_1 γ.1) (sec_103 y₁ M) (exists_bounded_conjugate_cocharacter h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap γ) hy
  one y _ := one_matrix_action y
  mul γ δ y hy := ⟨matrix_mul_action_eq_comp_apply _ _ y, by
    have := automorphy_factor_ne_zero_2 H h₁ (matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap δ) hy)
    rw [sec_103, sec_103, sec_103, Subgroup.coe_mul, local_parameter_mul, ← mul_assoc, (valuation_subring_coordinate_criterion H.cn (H.algebraic_adjoin_of_dimension_gap δ) hy).2.1, (valuation_subring_coordinate_criterion H.cn (H.algebraic_adjoin_of_dimension_gap δ) hy).2.1 (exists_bounded_integer_kernel_generators D y₁)]
    field_simp⟩
  exists_universal_support_polynomial γ y hy := by
    have a := norm_pos_iff.2 (automorphy_factor_ne_zero_2 H h₁ hy)
    rw [sec_103, (valuation_subring_coordinate_criterion H.cn (H.algebraic_adjoin_of_dimension_gap γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (cocharacter_bound_nonneg h₁ _)) (norm_nonneg _))
      (mul_nonneg (cocharacter_bound_nonneg h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, automorphy_norm_mul_sq H h₁ (matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap γ) hy), mul_comm (exists_bounded_conjugate_cocharacter h₁ y), automorphy_norm_mul_sq H h₁ hy, ← (valuation_subring_coordinate_criterion H.cn (H.algebraic_adjoin_of_dimension_gap γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (inner_product_bound_pos_1 (D := norm_leading_coeff_mul_le h₁) H.ch H.weighted_projectors_mul_inverse ((rebase_carrier h₁).ge hy)), one_le_log_norm_discr_sum y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (norm_leading_coeff_mul_le h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((rebase_carrier h₁).ge hy)
    rw [exists_bounded_conjugate_cocharacter, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := exists_arithmetic_entry_bound (D := D) H.hc
    have n := fun γ : D.norm_kronecker_eq_mul M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := exists_summable_inverse_power (fun (γ : D.norm_kronecker_eq_mul M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.algebraic_adjoin_of_dimension_gap γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (one_le_log_norm_discr_sum y) (one_le_log_norm_discr_sum (arithmeticAction_1 γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem exists_etale_chart_auxiliary (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.norm_kronecker_eq_mul M → complex_coordinate_condition D.n ℝ → ℂ, (∀ γ, D.DifferentiablePointGerm (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction_1 γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k) ∈ D.affine_pullback_mem ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k) * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y ^ k) (F 1) atTop O := by
  have K := exists_exponential_counting_parameters (M := M) H h₁
  have cm : ContinuousOn (exists_bounded_conjugate_cocharacter h₁) D.X := ((continuous_on_relation_bound (D := norm_leading_coeff_mul_le h₁) H.ch).mono (rebase_carrier h₁).ge).sqrt
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, o⟩ := K.mab_100 (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (ceil_div_gap_vanishes H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => cocharacter_bound_lt_one_off_center H h₁ (K.mem γ y₁ h₁) fun z => e (exists_embedding_transcendental_image H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [section_series_div_factor_pow]; exact K.eventually_norm_sub_fderiv_le_second_variable b tendsto_inv_pow_at_top_zero r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.exists_summable_growth_majorant b] with k ⟨u, q, hu, e⟩
  refine tsum_mem_affine_pullback c (fun γ => differentiable_germ_div_pow (hF γ) (automorphy_factor_mem H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.derivation_criterion_of_generators γ hy)).1) k)
    (hu.mul_right ((|C| / sum_100 D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.isi_100 (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := automorphy_norm_mul_sq H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (automorphy_factor_ne_zero_2 H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, lift_compatibility_of_intertwining, -, level_subgroup_of_matrix_and_polynomial, -⟩ := h y hy
  rw [sec_103, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have polynomial_bound_of_joint_filtration := (h y₁ h₁).2.1
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y‖ * exists_bounded_conjugate_cocharacter h₁ y = ν at a s p
  generalize sum_100 D y = G at s g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  generalize sum_100 D y₁ = G₁ at s g1 polynomial_bound_of_joint_filtration ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ lift_compatibility_of_intertwining g1.le polynomial_bound_of_joint_filtration))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have power_growth_estimate_of_le_pow : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := level_subgroup_of_matrix_and_polynomial.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) power_growth_estimate_of_le_pow)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem exists_local_automorphic_expansion (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.affine_pullback_mem, ∃ E : ℕ → complex_coordinate_condition D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.OrthogonalTripotentDecomposition M k (E k) ∧ has_normalized_inverse_data D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.norm_kronecker_eq_mul M => f (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (sum_100 D y * sum_100 D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := exists_etale_chart_auxiliary H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_reduction_of_auxiliary_bounds D
  have K := exists_exponential_counting_parameters (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, ‖f (arithmeticAction_1 γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction_1 γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_log_norm_discr_sum y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (arithmeticAction_1 γ.1 y)) (fun γ => (arithmetic_pullback_mem c (H.algebraic_adjoin_of_dimension_gap γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (arithmeticAction_1 γ.1 y) / sec_103 y₁ M γ y ^ k‖ * exists_bounded_conjugate_cocharacter h₁ y ^ k) ^ 2 = ‖∑' γ : D.norm_kronecker_eq_mul M, f (arithmeticAction_1 γ.1 y) /
      D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k‖ ^ 2 * (sum_100 D y * sum_100 D y₁) ^ k := fun k y hy => by
    rw [← section_series_div_factor_pow, ← automorphy_norm_mul_sq H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.norm_kronecker_eq_mul M, f (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (one_matrix_action y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.derivation_coordinate_valuation hf.2] with k ⟨m, cont_diff_at_smul_fderiv_apply⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / sum_100 D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (cont_diff_at_smul_fderiv_apply y hy).hasSum⟩
    · have l := K.exists_computable_theta_level (h := f) k ⟨δ, hδ⟩ hy
      simp only [exists_bezout_on_zero_locus, mul_le_small_rpow, ← section_series_div_factor_pow] at l
      rw [sec_103, (valuation_subring_coordinate_criterion H.cn (H.algebraic_adjoin_of_dimension_gap ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (automorphy_factor_ne_zero_2 H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (automorphy_factor_ne_zero_2 H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold local_parameter; ring))
    · rw [le_div_iff₀ (pow_pos (inner_product_bound_pos_1 H.ch H.weighted_projectors_mul_inverse h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold exists_bounded_conjugate_cocharacter; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.exists_bounded_local_ideal_expansion b hy fun γ => cocharacter_bound_lt_one_off_center H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem projective_bound_of_coeff_le : ClosedProjectiveEmbedding := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := exists_local_automorphic_expansion H h₁ h3; ⟨_, O, o, fun _ => automorphy_factor_ne_zero_2 H h₁, h⟩
theorem exists_local_orthogonal_decomposition : ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : transform_compatible D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.automorphy_factor_pow_ne_zero_and_continuous g y₁‖ = sum_100 D y₁ ∧ ∀ f ∈ D.affine_pullback_mem, ∃ E : ℕ → complex_coordinate_condition D.n ℝ → ℂ, (∀ᶠ k in atTop, D.OrthogonalTripotentDecomposition M k (E k) ∧ has_normalized_inverse_data D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.automorphy_factor_pow_ne_zero_and_continuous g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (sum_100 D y * sum_100 D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := exists_local_automorphic_expansion H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem analytic_matrix_condition_18 : eventually_exists_automorphic_matrix := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := exists_etale_chart_auxiliary H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C, C0, h⟩ := exists_arithmetic_entry_bound (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := exists_uniform_residue_bound ((val_166.eventually_submatrix_height_bounded fun y : D.X => (h' y y.2).2.2.2.2).map (negated_matrix_parameter_bound.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (local_parameter D γ.1⁻¹ * E D (arithmeticAction_1 γ.1 y)) i j)
    (fun γ => (arithmetic_pullback_mem c (H.algebraic_adjoin_of_dimension_gap γ) (((entrywise_intertwining_condition.const (local_parameter D γ.1⁻¹)).mul (analytic_condition_on_extension H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap γ) hy
      have a := h _ (H.algebraic_adjoin_of_dimension_gap γ⁻¹) _ m i
      rw [← matrix_mul_action_eq_comp_apply, Subgroup.coe_inv, inv_mul_cancel, one_matrix_action] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.norm_kronecker_eq_mul M, (local_parameter D γ.1⁻¹ * E D (arithmeticAction_1 γ.1 y)) i j / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k
  have l : Tendsto (fun k => D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (local_parameter D 1⁻¹ * E D (arithmeticAction_1 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, one_matrix_action, show local_parameter D 1 = 1 from matrix_lift_one, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (annihilator_estimate_of_mem H.ch H.weighted_projectors_mul_inverse h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.norm_kronecker_eq_mul M => (D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y₁ * local_parameter D γ.1) y ^ k)⁻¹ • (local_parameter D γ.1⁻¹ * E D (arithmeticAction_1 γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    has_sum_congr ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (has_sum_congr hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap ⟨δ, hδ⟩) hy)).unique (has_sum_congr ((((Equiv.mulRight (⟨δ, hδ⟩ : D.norm_kronecker_eq_mul M)).hasSum_iff.2
        (hs y hy)).mul_left (local_parameter D δ)).const_smul (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (aeval_preserves_congruence hy (local_parameter_action_1 (H.algebraic_adjoin_of_dimension_gap γ)).1 ((local_parameter_action_1 (H.algebraic_adjoin_of_dimension_gap γ)).2.2 y hy)).b
    rw [show (local_parameter D γ.1)⁻¹ = local_parameter D γ.1⁻¹ from inv_eq_right_inv (lift_mul_inv_and_inv_mul γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (annihilator_estimate_of_mem H.ch H.weighted_projectors_mul_inverse (matrix_action_mem_of_maps_le (H.algebraic_adjoin_of_dimension_gap γ) hy)).a,
      ← mul_assoc (local_parameter D _), sub_mul, one_mul, mul_assoc_of_mul_eq m, sub_self, smul_zero]
  · have z := valuation_subring_coordinate_criterion (γ := δ) H.cn (H.algebraic_adjoin_of_dimension_gap ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, matrix_mul_action_eq_comp_apply]
    rw [← mul_assoc (local_parameter D δ), ← local_parameter_mul, _root_.mul_inv_rev, mul_inv_cancel_left, local_parameter_mul, ← mul_assoc (exists_bounded_integer_kernel_generators D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end finite_scale_index.analytic_on_complex_ball.P
