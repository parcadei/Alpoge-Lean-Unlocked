module

public import P.DistNormalizedEqAbsShift_M03228

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (exi_106)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (entropy_le_of_observable signed_indicator_eq_and_abs eventually_scaled_shift_le eventually_exists_rat_combination normalized_prime_estimate restrict_coordinate_element)
export _root_.Ari_102.PrimeLocalAnalysis (finite_coordinate_integrable_and_norm_sq finite_projection_uniformization)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (weight_pairing_of_twisted_conjugacy)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem projection_entropy_eq_log_add : H (fin_110 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.eventually_norm_sub_fderiv_le_second_variable h h'
  have e : H (fin_110 B.I) = H (exi_114 B.X B.Y) :=
    le_antisymm (entropy_le_of_observable u.1 (B.trace_bound_observable_of_projection h h').2) (entropy_le_of_observable (finite_projection_uniformization _).1 (B.trace_bound_observable_of_projection h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
theorem sixth_power_filtration_bound (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : bou_100 (exi_114 B.X B.Y) z) : differential_coefficient_eval θ B z =
    filtration_level_condition_bounded_filtration_map (fin_110 B.I) (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => B.g (polynomial_bound_by_sixth_power v) • z) 6 ⊞₂ θ • finite_coordinate_element W B.I) := by
  have fix : ∀ v, bou_100 (fin_110 B.I) (B.g (polynomial_bound_by_sixth_power v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, specialize_coefficients⟩ := Prod.ext_iff.1 ((B.trace_bound_observable_of_projection h h').1 ω ω' e)
    change (prime_power_lift_condition_reindex _ B.X ω, prime_power_lift_condition_reindex _ B.Y ω) = (prime_power_lift_condition_reindex _ B.X ω', prime_power_lift_condition_reindex _ B.Y ω')
    rw [B.coordinate_variable, B.directional_valuation]
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, show exists_geometric_bound_of_generators q B.prime_level ω = _ from ex, show exists_geometric_bound_of_generators q' B.prime_exponent ω = _ from specialize_coefficients]
  rw [differential_coefficient_eval, signed_indicator_eq_and_abs (B := FilteredNilpotentGenerators.extract_weighted_indices B.I) (ker_finite_coordinate_projection _) (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) fix 6), FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices,
    one_smul]

end Shadow

theorem parameter_corner_bound {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} (Z : characteristic_locus → Γ) (u : W.M.F) :
    isi_100 (filtration_level_condition_bounded_filtration_map Z u) ≤ isi_100 u := by
  have cc := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
  have z0 : filtration_level_condition_bounded_filtration_map Z (0 : W.M.F) = 0 := Had_100.pro_108 cc fun g _ => pri_109 g
  have := (Had_100.lipschitz_with_proj cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (filtration_level_condition_bounded_filtration_map Z u) (filtration_level_condition_bounded_filtration_map Z 0) ≤ dist u 0 at this
  simpa [isi_100, z0] using this

theorem scale_le_twice {s : Sc} (h : 0 ≤ s.lam) : (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.weight_pairing_of_twisted_conjugacy := by unfold Sc.weight_pairing_of_twisted_conjugacy; positivity
  rw [nonnegative_scale_1, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

theorem theta_bound_of_rational_coordinates (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset prime_measure_index) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (fin_110 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      isi_100 w ≤ ∑ v, isi_100 (y v) + 2 * s.lam * √(H (fin_110 I)) + 8 ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.map_105 p.1 w) (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6 ⊞₂
          θ • finite_coordinate_element (A.res p.1) I) ≤ ∑ v, dist (A.map_105 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, log_height_ratio_le⟩ := uniform_box_prime_estimate hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := normalized_prime_estimate hA (c + 2)
  obtain ⟨C₃, box⟩ := eventually_exists_rat_combination hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [log_height_ratio_le, neg, box, eventually_scale_bounds, eventually_le_scale_parameter 18, eventually_mul_pow_le_scale 2 (C₁ + C₂ + 1), eventually_scaled_shift_le 2 0 c,
    eventually_scaled_shift_le 2 1 c, eventually_pos_and_antitone] with s log_height_ratio_le neg box ⟨t2, tendsto_coeff_sum_smul, h_le_3982⟩ h_loc_4146 monomial_ideal ti1 ti2 ⟨_, _, tpos, h_arg_14615⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.inu_100 (c + 1) ≤ s.inu_100 c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.inu_100 (c + 2) ≤ s.inu_100 c := by simpa using ti2
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have diagonal_exponent_le_add_one : s.inu_100 c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := exists_uniform_valuation_bound_of_is_algebraic 0 c c.zero_le
  have exists_theta_ne_zero : (0 : ℝ) ≤ θ := θ.2
  have h_loc_16094 : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have exists_affine_fourth_power_repr : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) tendsto_coeff_sum_smul 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right h_loc_4146 (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have h_le_5639 : 18 ≤ s.lam ^ 4 := h_loc_4146.trans (le_self_pow₀ (by linarith) (by norm_num))
  have orthogonal_projection_differential_condition : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul h_le_3982 h_le_3982 (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := log_height_ratio_le y R D hy (hR.trans (exists_uniform_valuation_bound_of_is_algebraic _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have h_loc_17792 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, iterated_directional_deriv, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left h_le_5639 (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [exists_uniform_valuation_bound_of_is_algebraic C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [exists_uniform_valuation_bound_of_is_algebraic (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : isi_100 (finite_coordinate_element A.toNormalizedMeasureAction I) = √(H (fin_110 I)) := by
    rw [← (finite_coordinate_integrable_and_norm_sq (W := A.toNormalizedMeasureAction) I).2, Real.sqrt_sq (matrix_norm_nonneg _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (finite_coordinate_element A.toNormalizedMeasureAction I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [dist_add_right_1] at nb
  change isi_100 _ ≤ isi_100 (θ • w₂) + isi_100 _ at nb
  change isi_100 w₂ ≤ _ + isi_100 _ at n₂
  change isi_100 w ≤ _ + isi_100 _ at n₀
  rw [gauss_valuation_smul] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have integral_base_of_positive_level : s.inu_100 (c + 4) ≤ s.inu_100 (c + 1) := h_arg_14615 (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.eve_100 m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      exists_uniform_valuation_bound_of_is_algebraic C₁ (C₁ + C₂ + C₃ + 1) (by omega), exists_uniform_valuation_bound_of_is_algebraic (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      exists_uniform_valuation_bound_of_is_algebraic C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have h_le_4597 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) exists_theta_ne_zero
    rw [mul_add] at h_le_4597
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (fin_110 I)))]
  · have e1 : dist (A.map_105 p.1 (θ • w₂)) (θ • finite_coordinate_element (A.res p.1) I) ≤ θ * s.inu_100 (c + 2) := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, ← restrict_coordinate_element]
      exact mul_le_mul_of_nonneg_left ((dist_map_to_residue_field_le _ _ _).trans d₂) exists_theta_ne_zero
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (dist_translate_scaled_sum _ _ _ _)).trans ?_)
    linarith only [k, integral_base_of_positive_level, ti1, ti2, e2, diagonal_exponent_le_add_one]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
