module
public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open Filter Topology PowerSeries

section Taylor

private def has_bivariate_series_value (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma has_bivariate_series_value.has_fpower_series_at_of_series_value {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma has_bivariate_series_value.analytic_at_zero_of_series {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) : AnalyticAt ℂ f 0 :=
  h.has_fpower_series_at_of_series_value.analyticAt

private lemma has_bivariate_series_value.plane_interpolation_bound {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : has_bivariate_series_value f s) (h' : has_bivariate_series_value f s') :
    s = s' := by
  have e := h.has_fpower_series_at_of_series_value.eq_formalMultilinearSeries h'.has_fpower_series_at_of_series_value
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma has_bivariate_series_value.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) (e : f =ᶠ[𝓝 0] g) :
    has_bivariate_series_value g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma has_bivariate_series_value.summable_norm_q_expansion {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.has_fpower_series_at_of_series_value
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma has_bivariate_series_value_const (c : ℂ) : has_bivariate_series_value (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma has_bivariate_series_value.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_bivariate_series_value f s) (hg : has_bivariate_series_value g t) :
    has_bivariate_series_value (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma has_bivariate_series_value.fg_adjoin_and_is_transcendence_basis {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_bivariate_series_value f s) (hg : has_bivariate_series_value g t) :
    has_bivariate_series_value (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma has_bivariate_series_value.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : has_bivariate_series_value f s) (hg : has_bivariate_series_value g t) :
    has_bivariate_series_value (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.summable_norm_q_expansion, hg.summable_norm_q_expansion] with q h1 h2 n1 power_growth_estimate_of_le_pow
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_local_transform => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_local_transform
    rw [← exists_compatible_local_transform, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 power_growth_estimate_of_le_pow]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 power_growth_estimate_of_le_pow).of_norm.hasSum

private lemma has_bivariate_series_value.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) (n : ℕ) :
    has_bivariate_series_value (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using has_bivariate_series_value_const 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def taylor_series (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma analytic_has_series_value {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    has_bivariate_series_value f (taylor_series f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [taylor_series, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma constant_coeff_analytic_series (f : ℂ → ℂ) : constantCoeff (taylor_series f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [taylor_series]

private lemma has_bivariate_series_value.derivative_coeff_bound {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : has_bivariate_series_value f s) :
    has_bivariate_series_value (deriv f) (PowerSeries.derivative s) := by
  have hf := h.analytic_at_zero_of_series
  have hs : s = taylor_series f := h.plane_interpolation_bound (analytic_has_series_value hf)
  suffices e : PowerSeries.derivative s = taylor_series (deriv f) by
    rw [e]; exact analytic_has_series_value hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [taylor_series, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section affine_ratio_cover_point_coordinates

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def x_coord (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def affine_y (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * x_coord W L z - W.a₃) / 2

private noncomputable def normalized_x_coordinate_1 (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def weierstrass_y_derivative (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * normalized_x_coordinate_1 W L z - W.a₃ * z ^ 3) / 2

private noncomputable def elliptic_function (z : ℂ) : ℂ := -(z * normalized_x_coordinate_1 W L z) / weierstrass_y_derivative W L z

private noncomputable def weierstrass_function (z : ℂ) : ℂ := -z ^ 3 / weierstrass_y_derivative W L z

private lemma weierstrass_p_except_zero (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma deriv_weierstrass_p_except_zero (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma normalized_x_formula {z : ℂ} (hz : z ≠ 0) : normalized_x_coordinate_1 W L z = z ^ 2 * x_coord W L z := by
  rw [normalized_x_coordinate_1, weierstrass_p_except_zero, x_coord]
  field_simp
  ring

private lemma scaled_y_eq_cube_mul_affine_y {z : ℂ} (hz : z ≠ 0) : weierstrass_y_derivative W L z = z ^ 3 * affine_y W L z := by
  rw [weierstrass_y_derivative, normalized_x_formula W L hz, deriv_weierstrass_p_except_zero, affine_y]
  field_simp
  ring

private lemma normalized_x_zero : normalized_x_coordinate_1 W L 0 = 1 := by simp [normalized_x_coordinate_1]

private lemma weierstrass_y_derivative_zero : weierstrass_y_derivative W L 0 = -1 := by
  simp [weierstrass_y_derivative, normalized_x_zero]

private lemma analytic_at_normalized_x_zero : AnalyticAt ℂ (normalized_x_coordinate_1 W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold normalized_x_coordinate_1
  fun_prop

private lemma analytic_at_weierstrass_y_derivative : AnalyticAt ℂ (weierstrass_y_derivative W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := analytic_at_normalized_x_zero W L
  unfold weierstrass_y_derivative
  fun_prop

private lemma analytic_at_local_parameter : AnalyticAt ℂ (elliptic_function W L) 0 :=
  (analyticAt_id.mul (analytic_at_normalized_x_zero W L)).neg.div (analytic_at_weierstrass_y_derivative W L)
    (by rw [weierstrass_y_derivative_zero]; norm_num)

private lemma analytic_at_local_auxiliary : AnalyticAt ℂ (weierstrass_function W L) 0 :=
  (analyticAt_id.pow 3).neg.div (analytic_at_weierstrass_y_derivative W L) (by rw [weierstrass_y_derivative_zero]; norm_num)

private lemma local_parameter_zero : elliptic_function W L 0 = 0 := by simp [elliptic_function]

private lemma weierstrass_analytic_map_zero : weierstrass_function W L 0 = 0 := by simp [weierstrass_function]

private lemma local_parameter_eq_neg_x_div_y {z : ℂ} (hz : z ≠ 0) : elliptic_function W L z = -x_coord W L z / affine_y W L z := by
  rw [elliptic_function, normalized_x_formula W L hz, scaled_y_eq_cube_mul_affine_y W L hz]
  calc -(z * (z ^ 2 * x_coord W L z)) / (z ^ 3 * affine_y W L z)
      = z ^ 3 * -x_coord W L z / (z ^ 3 * affine_y W L z) := by ring
    _ = -x_coord W L z / affine_y W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma auxiliary_parameter_eq_neg_one_div_y {z : ℂ} (hz : z ≠ 0) : weierstrass_function W L z = -1 / affine_y W L z := by
  rw [weierstrass_function, scaled_y_eq_cube_mul_affine_y W L hz]
  calc -z ^ 3 / (z ^ 3 * affine_y W L z) = z ^ 3 * -1 / (z ^ 3 * affine_y W L z) := by ring
    _ = -1 / affine_y W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma affine_coords_weierstrass_eq (hW : is_period_pair W L) {z : ℂ} (hz : z ∉ L.lattice) :
    affine_y W L z ^ 2 + W.a₁ * x_coord W L z * affine_y W L z + W.a₃ * affine_y W L z =
      x_coord W L z ^ 3 + W.a₂ * x_coord W L z ^ 2 + W.a₄ * x_coord W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [affine_y, x_coord, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end affine_ratio_cover_point_coordinates

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma has_deriv_at_weierstrass_p {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma has_deriv_at_weierstrass_p_prime {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma deriv_weierstrass_p_prime_1 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have house_zero_2 : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := has_deriv_at_weierstrass_p L hz
  have h1 := ((has_deriv_at_weierstrass_p_prime L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq house_zero_2
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma local_parameter_deriv_identity (X Y D Q : ℂ) (hY : Y ≠ 0) (h_loc_5800 : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * h_loc_5800
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma weierstrass_local_coordinate_equation (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma weierstrass_derivative_nonvanishing : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrass_y_derivative W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((analytic_at_weierstrass_y_derivative W L).continuousAt.eventually_ne (by rw [weierstrass_y_derivative_zero]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma regularity_of_normalized_coordinates {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrass_y_derivative W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ affine_y W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [scaled_y_eq_cube_mul_affine_y W L hz, h, mul_zero]
  · rw [deriv_weierstrass_p_except_zero, h]
    field_simp
    ring

private lemma eventually_weierstrass_equation (hW : is_period_pair W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    weierstrass_function W L z = elliptic_function W L z ^ 3 + W.a₁ * elliptic_function W L z * weierstrass_function W L z +
      W.a₂ * elliptic_function W L z ^ 2 * weierstrass_function W L z + W.a₃ * weierstrass_function W L z ^ 2 +
      W.a₄ * elliptic_function W L z * weierstrass_function W L z ^ 2 + W.a₆ * weierstrass_function W L z ^ 3 := by
  filter_upwards [weierstrass_derivative_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [local_parameter_zero, weierstrass_analytic_map_zero]
  obtain ⟨h_mem_2075, hy, -⟩ := regularity_of_normalized_coordinates W L hz hg
  rw [local_parameter_eq_neg_x_div_y W L hz, auxiliary_parameter_eq_neg_one_div_y W L hz]
  exact weierstrass_local_coordinate_equation W _ _ hy (affine_coords_weierstrass_eq W L hW h_mem_2075)

private lemma has_deriv_at_local_parameter_zero : HasDerivAt (elliptic_function W L) 1 0 := by
  have hX := (analytic_at_normalized_x_zero W L).differentiableAt.hasDerivAt
  have hY := (analytic_at_weierstrass_y_derivative W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [weierstrass_y_derivative_zero]; norm_num)
  have e : elliptic_function W L = fun z => -(z * normalized_x_coordinate_1 W L z) / weierstrass_y_derivative W L z := rfl
  rw [e]
  convert h using 1
  simp [normalized_x_zero, weierstrass_y_derivative_zero]

private lemma local_coordinate_differential_equation (hW : is_period_pair W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (elliptic_function W L) (1 - W.a₁ * elliptic_function W L z - W.a₂ * elliptic_function W L z ^ 2 -
      2 * W.a₃ * weierstrass_function W L z - 2 * W.a₄ * elliptic_function W L z * weierstrass_function W L z -
      3 * W.a₆ * weierstrass_function W L z ^ 2) z := by
  filter_upwards [weierstrass_derivative_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [local_parameter_zero, weierstrass_analytic_map_zero] using has_deriv_at_local_parameter_zero W L
  obtain ⟨h_mem_2075, hy, hD⟩ := regularity_of_normalized_coordinates W L hz hg
  have hP := has_deriv_at_weierstrass_p L h_mem_2075
  have hX : HasDerivAt (x_coord W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (affine_y W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((has_deriv_at_weierstrass_p_prime L h_mem_2075).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -x_coord W L u / affine_y W L u) =ᶠ[𝓝 z] elliptic_function W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h_mem_2075] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [local_parameter_eq_neg_x_div_y W L hu0]
  rw [local_parameter_eq_neg_x_div_y W L hz, auxiliary_parameter_eq_neg_one_div_y W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine local_parameter_deriv_identity W _ _ _ _ hy rfl ?_ (affine_coords_weierstrass_eq W L hW h_mem_2075)
  rw [deriv_weierstrass_p_prime_1 L h_mem_2075 hD, hW.1, x_coord]
  ring

private lemma eventually_eq_uniformization : ∀ᶠ z in 𝓝 (0 : ℂ), weierstrass_function W L z = weierstrass_uniformization W L z := by
  filter_upwards [weierstrass_derivative_nonvanishing W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [weierstrass_analytic_map_zero, weierstrass_uniformization, L.lattice.zero_mem]
  obtain ⟨h_mem_2075, -, -⟩ := regularity_of_normalized_coordinates W L hz hg
  simp only [weierstrass_uniformization, h_mem_2075, ↓reduceIte]
  rw [auxiliary_parameter_eq_neg_one_div_y W L hz, affine_y, x_coord, div_div_eq_mul_div]
  ring

end Derivative

theorem weierstrass_uniformization_condition : weierstrass_polynomial_condition_2 := by
  intro W L hW φ g h_le_170 hg
  have sg : has_bivariate_series_value g φ := hg
  have h_analytic_10 : AnalyticAt ℂ g 0 := sg.analytic_at_zero_of_series
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using h_le_170
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using h_analytic_10.continuousAt.tendsto
  set t := elliptic_function W L ∘ g
  set w := weierstrass_function W L ∘ g
  have h_analytic_26 : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (elliptic_function W L) (g 0) by rw [hg0]; exact analytic_at_local_parameter W L).comp h_analytic_10
  have h_analytic_48 : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (weierstrass_function W L) (g 0) by rw [hg0]; exact analytic_at_local_auxiliary W L).comp h_analytic_10
  have st := analytic_has_series_value h_analytic_26
  have ope_100 := analytic_has_series_value h_analytic_48
  set residue_approximation_of_discrete_norm := taylor_series t
  set ws := taylor_series w
  refine ⟨(residue_approximation_of_discrete_norm, ws), ?_, ?_, ?_⟩
  · unfold satisfies_weierstrass_equation
    refine ⟨?_, ?_, ?_⟩
    · simp [residue_approximation_of_discrete_norm, constant_coeff_analytic_series, t, hg0, local_parameter_zero]
    · simp [ws, constant_coeff_analytic_series, w, hg0, weierstrass_analytic_map_zero]
    · have lower_block_projection_1 := (((((st.pow 3).add (((has_bivariate_series_value_const W.a₁).mul st).mul ope_100)).add
        (((has_bivariate_series_value_const W.a₂).mul (st.pow 2)).mul ope_100)).add ((has_bivariate_series_value_const W.a₃).mul (ope_100.pow 2))).add
        (((has_bivariate_series_value_const W.a₄).mul st).mul (ope_100.pow 2))).add ((has_bivariate_series_value_const W.a₆).mul (ope_100.pow 3))
      refine ope_100.plane_interpolation_bound (lower_block_projection_1.congr ?_)
      filter_upwards [hgt.eventually (eventually_weierstrass_equation W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold formal_curve_condition
    refine ⟨h_le_170, ?_⟩
    have sU := (((((has_bivariate_series_value_const 1).fg_adjoin_and_is_transcendence_basis ((has_bivariate_series_value_const W.a₁).mul st)).fg_adjoin_and_is_transcendence_basis
      ((has_bivariate_series_value_const W.a₂).mul (st.pow 2))).fg_adjoin_and_is_transcendence_basis
      (((has_bivariate_series_value_const 2).mul (has_bivariate_series_value_const W.a₃)).mul ope_100)).fg_adjoin_and_is_transcendence_basis
      ((((has_bivariate_series_value_const 2).mul (has_bivariate_series_value_const W.a₄)).mul st).mul ope_100)).fg_adjoin_and_is_transcendence_basis
      (((has_bivariate_series_value_const 3).mul (has_bivariate_series_value_const W.a₆)).mul (ope_100.pow 2))
    have e := (st.derivative_coeff_bound).plane_interpolation_bound ((sg.derivative_coeff_bound.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (local_coordinate_differential_equation W L hW),
      h_analytic_10.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact ope_100.congr (hgt.eventually (eventually_eq_uniformization W L))

end Corollaries_1
