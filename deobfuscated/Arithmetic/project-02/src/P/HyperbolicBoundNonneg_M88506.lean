import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.LocalImplicitFunctionEstimate_M51402
import P.ExistsChartDenominatorOutsidePrime_M59145
import P.ExistsExponentRatioBound_M81315

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1
open PolynomialDifferentials_3

variable {n : ℕ}

private theorem hyperbolic_bound_nonneg (ξ : Space_1 n) : 0 ≤ exists_bounded_radical_certificate ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_le_shifted_norm_mul (ξ : Space_1 n) : 1 + ‖ξ‖ ≤ 2 + exists_bounded_radical_certificate ξ := by
  have h0 := hyperbolic_bound_nonneg ξ
  have h : ‖ξ‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ exists_bounded_radical_certificate ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem two_le_two_add_radical (ξ : Space_1 n) : 2 ≤ 2 + exists_bounded_radical_certificate ξ := by
  linarith [hyperbolic_bound_nonneg ξ]

private theorem mul_pow_mono {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (h_loc_12429 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul h_loc_12429 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans h_loc_12429)

private theorem eval_rat_func_const (c : MvPolynomial (Fin n) ℂ) (q : Space_1 n × ℂ) :
    eval_nested_mv_polynomial (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem norm_prod_sub_eq_max (x y : Space_1 n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem nested_polynomial_local_growth_bound {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (FilteredCoefficientConditions : ℝ) (auxiliary_matrix_minor : ℕ), 1 ≤ FilteredCoefficientConditions ∧ ∀ i (p₀ q q' : Space_1 n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖eval_nested_mv_polynomial (Q i) p₀‖ ≤ FilteredCoefficientConditions * (1 + ‖p₀‖) ^ auxiliary_matrix_minor ∧
      ‖eval_nested_mv_polynomial (Q i) q - eval_nested_mv_polynomial (Q i) q'‖ ≤ FilteredCoefficientConditions * (1 + ‖p₀‖) ^ auxiliary_matrix_minor * ‖q - q'‖ := by
  choose C D hC noe_100 using fun i => differential_condition_polynomial_eval (Q i)
  choose C' D' hC' hloc using fun i => (differential_condition_polynomial_eval (Q i)).exists_chart_denominator_outside_prime
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have h_loc_17455 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have h_loc_20039 : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((noe_100 i p₀ p₀).1).trans
      (mul_pow_mono (hC i) h_loc_17455 (by linarith [norm_nonneg p₀]) le_rfl h_loc_20039)
  · have h_loc_17455 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have h_loc_20039 : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (mul_pow_mono (hC' i) h_loc_17455 (by linarith [norm_nonneg p₀]) le_rfl h_loc_20039) (norm_nonneg _))

private theorem graph_coordinates_polynomial_growth (Z : SeparatingFormFamily n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.homogeneous_system_of_integral_extension,
    ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ≤ C * (2 + exists_bounded_radical_certificate p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + exists_bounded_radical_certificate p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := evaluation_differential_polynomial_condition Z.scaled_ball_mean_le_integral
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := exists_polynomial_growth_bound_for_roots Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (mul_pow_mono hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_shifted_norm_mul p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (mul_pow_mono hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_shifted_norm_mul p.1) (by omega))

private theorem norm_div_sub_div_le (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem small_radius_error_estimate {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (congruent_one_pow : ε ≤ 1) (hδ : δ = ε * M) (prime_measure_eq_3 : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (hlo_102 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have h_loc_7041 : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have h_le_2164 : ε ≤ ε * M := by nlinarith
  have h_le_2056 : ε / 2 ≤ δ' := by rw [hδ] at prime_measure_eq_3; linarith
  have h_le_4556 : ε ≤ δ := by rw [hδ]; exact h_le_2164
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have h_loc_4964 : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le congruent_one_pow (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le congruent_one_pow (by omega)
  have h_le_6255 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) congruent_one_pow
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le h_le_2056 e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right h_le_6255 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this h_loc_4964 hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le h_le_4556 e) (pow_le_pow_left₀ hq.le h_le_2056 e) (by positivity)
        (pow_nonneg (hε.le.trans h_le_4556) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem invariant_system_nonempty (Z : SeparatingFormFamily n) : Z.homogeneous_system_of_integral_extension.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space_1 n, MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.period_discriminant_ne_zero (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have exists_weighted_homogeneous_monic_relation : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ exists_weighted_homogeneous_monic_relation
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [eval_nested_mv_polynomial, Polynomial.eval_map] using hs


private theorem invariant_family_local_estimate (Z : SeparatingFormFamily n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {h_loc_13854 : Space_1 n} {s₀ : ℂ} (hp : (h_loc_13854, s₀) ∈ Z.homogeneous_system_of_integral_extension) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (congruent_one_pow : ε ≤ 1) (h_loc_11568 : ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ = ε * M)
    (h_le_7852 : ε ≤ ‖eval_nested_mv_polynomial Z.eqn.derivative (h_loc_13854, s₀)‖)
    (hlo_102 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (bind_map_algebra_map : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial Z.eqn q - eval_nested_mv_polynomial Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (h_loc_4814 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial Z.eqn.derivative q - eval_nested_mv_polynomial Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (h_loc_15298 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral - MvPolynomial.eval q'.1 Z.scaled_ball_mean_le_integral‖ ≤ M * ‖q - q'‖)
    (h_loc_5900 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral ^ e - MvPolynomial.eval q'.1 Z.scaled_ball_mean_le_integral ^ e‖ ≤ M * ‖q - q'‖)
    (coordinate_weight_family : ∀ i, ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial (S i) q - eval_nested_mv_polynomial (S i) q'‖ ≤ M * ‖q - q'‖)
    (image_mem_span : ∀ i, ‖eval_nested_mv_polynomial (S i) (h_loc_13854, s₀)‖ ≤ M) :
    ∃ t : Space_1 n → ℂ, ∃ ρ > 0, (Z.evaluation_chart_condition (ball h_loc_13854 r) t ∧ t h_loc_13854 = s₀ ∧
        ∀ ξ ∈ ball h_loc_13854 r, ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ∧
          ‖Z.tangent_minor_cross_identity S e (ξ, t ξ) - Z.tangent_minor_cross_identity S e (h_loc_13854, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball h_loc_13854 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → eval_nested_mv_polynomial Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : eval_nested_mv_polynomial Z.eqn (h_loc_13854, s₀) = 0 := hp.1
  have first_period_eq : 0 < M := by linarith
  have homogeneous_component_eq_self_1 : ‖(h_loc_13854, s₀) - (h_loc_13854, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ with h_arg_4088
  have prime_bound_le : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := eval_nested_mv_polynomial Z.eqn.derivative (h_loc_13854, s₀) with h_arg_14554
  have h_le_6593 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at h_le_7852; linarith
  have h_lt_382 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have h_loc_809 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le congruent_one_pow (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h_loc_809 (mul_pos (pow_pos first_period_eq 2) hr).le]
  have h_loc_6186 : ε ^ 2 ≤ ε := by nlinarith
  have h_le_921 : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos first_period_eq hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos first_period_eq 2) hr).le
    nlinarith
  have h_le_8827 : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with h_arg_4263
  have h_lt_505 : 0 < ρ := div_pos hε0 (by linarith)
  have h_lt_894 : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_le_5827 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_le_4686 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [h_arg_4263]; field_simp
    linarith
  have has_deriv_at_radial_eval : ∀ x ∈ ball h_loc_13854 r, ∀ s ∈ closedBall s₀ ρ,
      ‖eval_nested_mv_polynomial Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (h_loc_13854, s₀)‖ ≤ ρ := by rw [norm_prod_sub_eq_max]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (h_loc_13854, s₀)‖ := h_loc_4814 _ _ (hd.trans h_le_5827) homogeneous_component_eq_self_1
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd first_period_eq.le
      _ ≤ _ := h_le_4686
  have h_loc_7251 : ∀ x y : Space_1 n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [norm_prod_sub_eq_max, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have h_ne_zero_818 : ∀ x ∈ ball h_loc_13854 r, ‖eval_nested_mv_polynomial Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := bind_map_algebra_map (x, s₀) (h_loc_13854, s₀) (by rw [h_loc_7251]; linarith) homogeneous_component_eq_self_1
    rw [hp1, sub_zero, h_loc_7251] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le first_period_eq.le)
  have hstart : ∀ x ∈ ball h_loc_13854 r, 2 * ‖eval_nested_mv_polynomial Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (h_ne_zero_818 x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [h_arg_4263, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_7852 hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have abv_100 : 2 * ‖eval_nested_mv_polynomial Z.eqn (x, s₀)‖ * (4 * M) = ‖eval_nested_mv_polynomial Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball h_loc_13854 r, ∀ y ∈ ball h_loc_13854 r, ∀ s ∈ closedBall s₀ ρ,
      ‖eval_nested_mv_polynomial Z.eqn (x, s) - eval_nested_mv_polynomial Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (h_loc_13854, s₀)‖ ≤ 1 := by rw [norm_prod_sub_eq_max]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (h_loc_13854, s₀)‖ ≤ 1 := by rw [norm_prod_sub_eq_max]; exact max_le (by linarith) (by linarith)
    have := bind_map_algebra_map _ _ h1 h2
    rwa [h_loc_7251] at this
  obtain ⟨t, htd, ht⟩ := DerivativeAsymptotics.local_implicit_function_estimate (F := fun q : Space_1 n × ℂ => eval_nested_mv_polynomial Z.eqn q)
    (F' := fun q => eval_nested_mv_polynomial Z.eqn.derivative q) (differentiable_polynomial_eval Z.eqn)
    (fun x s => has_deriv_at_eval_of_stationary_coeffs Z.eqn x s) h_le_6593 has_deriv_at_radial_eval hstart hlip
  have exc_101 : t h_loc_13854 = s₀ := ((ht h_loc_13854 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self h_lt_505.le) hp1).symm
  have h_ne_zero_285 : ∀ ξ ∈ ball h_loc_13854 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral - MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ ≤ M * ‖(ξ, s₀) - (h_loc_13854, s₀)‖ :=
      h_loc_15298 (ξ, s₀) (h_loc_13854, s₀) (by rw [h_loc_7251]; linarith) homogeneous_component_eq_self_1
    rw [h_loc_7251] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral) (MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - h_loc_13854‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le first_period_eq.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [h_loc_11568]; linarith
    linarith
  have h_exists_69 : Z.evaluation_chart_condition (ball h_loc_13854 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := h_ne_zero_285 ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, h_lt_505, ⟨h_exists_69, exc_101, fun ξ hξ => ⟨h_ne_zero_285 ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have h_loc_11991 := mem_ball_iff_norm.1 hξ
  have denominator_mul_height_le_prod := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := h_ne_zero_818 ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left h_le_7852 (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, SeparatingFormFamily.tangent_minor_cross_identity]
  have h_loc_8654 : MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral ^ e ≠ 0 := pow_ne_zero _ hp.2
  have h_le_6526 : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ^ e ≠ 0 := pow_ne_zero _ (h_exists_69.2.2 ξ hξ).2
  refine (norm_div_sub_div_le _ _ _ _ h_loc_8654 h_le_6526).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (h_loc_13854, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [norm_prod_sub_eq_max]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have h_loc_19040 : ‖(ξ, t ξ) - (h_loc_13854, s₀)‖ ≤ 1 := by
    rw [norm_prod_sub_eq_max]; exact max_le (by linarith) hτ1
  have ha := (coordinate_weight_family i (ξ, t ξ) (h_loc_13854, s₀) h_loc_19040 homogeneous_component_eq_self_1).trans (mul_le_mul_of_nonneg_left hd first_period_eq.le)
  have hc : ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral ^ e - MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral ^ e - MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ^ e‖ ≤
        M * ‖(h_loc_13854, s₀) - (ξ, s₀)‖ := h_loc_5900 (h_loc_13854, s₀) (ξ, s₀) homogeneous_component_eq_self_1 (by rw [h_loc_7251]; linarith)
    rw [h_loc_7251, norm_sub_rev h_loc_13854 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left h_loc_11991.le first_period_eq.le)
  exact small_radius_error_estimate e hM1 hr.le hε0 congruent_one_pow h_loc_11568 (by linarith [h_ne_zero_285 ξ hξ]) hτ hlo_102 (norm_nonneg _) ha (image_mem_span i)
    (norm_nonneg _) hc


private theorem exists_local_evaluation_chart_1 (Z : SeparatingFormFamily n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ^ K / (C * (2 + exists_bounded_radical_certificate p.1) ^ D) →
      ∃ t : Space_1 n → ℂ, ∃ ρ > 0, (Z.evaluation_chart_condition (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ∧
          ‖Z.tangent_minor_cross_identity S e (ξ, t ξ) - Z.tangent_minor_cross_identity S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → eval_nested_mv_polynomial Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.exists_integer_of_power_basis_exists_root
  obtain ⟨FilteredCoefficientConditions, auxiliary_matrix_minor, mem_of_coeff_mem, noe_100⟩ := nested_polynomial_local_growth_bound
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.scaled_ball_mean_le_integral, Polynomial.C (Z.scaled_ball_mean_le_integral ^ e), B])
  obtain ⟨ValuationPullbackBounds, DualDerivationBasis, h_loc_1261, scaled_root_bound⟩ := exists_polynomial_growth_bound_for_roots Z.eqn Z.monic
  have h_loc_14170 : 0 < FilteredCoefficientConditions := by linarith
  refine ⟨2 ^ (e + 4) * (FilteredCoefficientConditions * (2 + ValuationPullbackBounds) ^ auxiliary_matrix_minor) ^ (2 * e + 4), (DualDerivationBasis + 1) * auxiliary_matrix_minor * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos h_loc_14170 (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨h_loc_13854, s₀⟩ hp r hr h_le_7653
  dsimp only at h_le_7653 ⊢
  have hp1 : eval_nested_mv_polynomial Z.eqn (h_loc_13854, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + exists_bounded_radical_certificate h_loc_13854 := two_le_two_add_radical h_loc_13854
  set u := 2 + exists_bounded_radical_certificate h_loc_13854 with h_arg_6372
  set W := 1 + ‖(h_loc_13854, s₀)‖ with h_arg_5154
  have polynomial_condition_6 : 1 ≤ W := by linarith [norm_nonneg (h_loc_13854, s₀)]
  have h_le_4685 : W ≤ (2 + ValuationPullbackBounds) * u ^ (DualDerivationBasis + 1) := by
    have h1 : ‖(h_loc_13854, s₀)‖ ≤ ‖h_loc_13854‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg h_loc_13854])
    have h2 : 1 + ‖h_loc_13854‖ ≤ u := norm_le_shifted_norm_mul h_loc_13854
    have h3 : ‖s₀‖ ≤ ValuationPullbackBounds * u ^ DualDerivationBasis :=
      (scaled_root_bound h_loc_13854 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 DualDerivationBasis) h_loc_1261)
    have h4 : u ≤ u ^ (DualDerivationBasis + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (DualDerivationBasis + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : ValuationPullbackBounds * u ^ DualDerivationBasis ≤ ValuationPullbackBounds * u ^ (DualDerivationBasis + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) h_loc_1261
    have abv_100 : 0 ≤ u ^ (DualDerivationBasis + 1) := by positivity
    nlinarith
  set M := FilteredCoefficientConditions * W ^ auxiliary_matrix_minor with h_arg_10869
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le mem_of_coeff_mem (one_le_pow₀ polynomial_condition_6)
  have first_period_eq : 0 < M := by linarith
  have h_loc_8730 : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (FilteredCoefficientConditions * (2 + ValuationPullbackBounds) ^ auxiliary_matrix_minor) ^ (2 * e + 4) * u ^ ((DualDerivationBasis + 1) * auxiliary_matrix_minor * (2 * e + 4)) := by
    have : M ≤ FilteredCoefficientConditions * (2 + ValuationPullbackBounds) ^ auxiliary_matrix_minor * u ^ ((DualDerivationBasis + 1) * auxiliary_matrix_minor) := by
      rw [h_arg_10869, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_le_4685 auxiliary_matrix_minor) h_loc_14170.le
    rw [mul_assoc, pow_mul _ ((DualDerivationBasis + 1) * auxiliary_matrix_minor), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ first_period_eq.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral‖ with h_arg_4088
  have prime_bound_le : 0 < δ := norm_pos_iff.mpr hp.2
  have homogeneous_component_eq_self_1 : ‖(h_loc_13854, s₀) - (h_loc_13854, s₀)‖ ≤ 1 := by simp
  have bind_map_algebra_map : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial Z.eqn q - eval_nested_mv_polynomial Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (noe_100 (Sum.inr 0) (h_loc_13854, s₀) q q' hq hq').2
  have h_loc_4814 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial Z.eqn.derivative q - eval_nested_mv_polynomial Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (noe_100 (Sum.inr 1) (h_loc_13854, s₀) q q' hq hq').2
  have h_loc_15298 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral - MvPolynomial.eval q'.1 Z.scaled_ball_mean_le_integral‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖eval_nested_mv_polynomial (Polynomial.C Z.scaled_ball_mean_le_integral) q - eval_nested_mv_polynomial (Polynomial.C Z.scaled_ball_mean_le_integral) q'‖ ≤ M * ‖q - q'‖ :=
      (noe_100 (Sum.inr 2) (h_loc_13854, s₀) q q' hq hq').2
    rwa [eval_rat_func_const, eval_rat_func_const] at h
  have h_loc_5900 : ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.scaled_ball_mean_le_integral ^ e - MvPolynomial.eval q'.1 Z.scaled_ball_mean_le_integral ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖eval_nested_mv_polynomial (Polynomial.C (Z.scaled_ball_mean_le_integral ^ e)) q - eval_nested_mv_polynomial (Polynomial.C (Z.scaled_ball_mean_le_integral ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (noe_100 (Sum.inr 3) (h_loc_13854, s₀) q q' hq hq').2
    rwa [eval_rat_func_const, eval_rat_func_const, map_pow, map_pow] at h
  have coordinate_weight_family : ∀ i, ∀ q q' : Space_1 n × ℂ, ‖q - (h_loc_13854, s₀)‖ ≤ 1 → ‖q' - (h_loc_13854, s₀)‖ ≤ 1 →
      ‖eval_nested_mv_polynomial (S i) q - eval_nested_mv_polynomial (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (noe_100 (Sum.inl i) (h_loc_13854, s₀) q q' hq hq').2
  have chart_repr_eventually_eq_comp : ‖eval_nested_mv_polynomial B (h_loc_13854, s₀)‖ ≤ M := (noe_100 (Sum.inr 4) (h_loc_13854, s₀) _ _ homogeneous_component_eq_self_1 homogeneous_component_eq_self_1).1
  have image_mem_span : ∀ i, ‖eval_nested_mv_polynomial (S i) (h_loc_13854, s₀)‖ ≤ M := fun i => (noe_100 (Sum.inl i) (h_loc_13854, s₀) _ _ homogeneous_component_eq_self_1 homogeneous_component_eq_self_1).1
  have h_le_2663 : δ ≤ M := by
    have h : ‖eval_nested_mv_polynomial (Polynomial.C Z.scaled_ball_mean_le_integral) (h_loc_13854, s₀)‖ ≤ M := (noe_100 (Sum.inr 2) (h_loc_13854, s₀) _ _ homogeneous_component_eq_self_1 homogeneous_component_eq_self_1).1
    rwa [eval_rat_func_const] at h
  set lam := eval_nested_mv_polynomial Z.eqn.derivative (h_loc_13854, s₀) with h_arg_14554
  have h_loc_9115 : MvPolynomial.eval h_loc_13854 Z.scaled_ball_mean_le_integral = eval_nested_mv_polynomial B (h_loc_13854, s₀) * lam := by
    have h := congrArg (fun Q => eval_nested_mv_polynomial Q (h_loc_13854, s₀)) hAB
    simp only [eval_nested_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have homogeneous_pred : δ ≤ M * ‖lam‖ := by
    rw [h_arg_4088, h_loc_9115, norm_mul]; exact mul_le_mul_of_nonneg_right chart_repr_eventually_eq_comp (norm_nonneg _)
  have h_le_6593 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at homogeneous_pred; linarith
  set ε := δ / M with h_arg_9815
  have hε0 : 0 < ε := div_pos prime_bound_le first_period_eq
  have congruent_one_pow : ε ≤ 1 := (div_le_one first_period_eq).2 h_le_2663
  have h_le_7852 : ε ≤ ‖lam‖ := (div_le_iff₀ first_period_eq).2 (by linarith [homogeneous_pred])
  have h_loc_11568 : δ = ε * M := by rw [h_arg_9815]; field_simp
  have hlo_102 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have h_loc_20016 : 0 < 2 ^ (e + 4) * (FilteredCoefficientConditions * (2 + ValuationPullbackBounds) ^ auxiliary_matrix_minor) ^ (2 * e + 4) * u ^ ((DualDerivationBasis + 1) * auxiliary_matrix_minor * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos h_loc_14170 (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left h_loc_8730 hr.le).trans ((le_div_iff₀ h_loc_20016).1 h_le_7653)
    rw [h_loc_11568, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos first_period_eq _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact invariant_family_local_estimate Z N e S hp hr hM1 hε0 congruent_one_pow h_loc_11568 h_le_7852 hlo_102 bind_map_algebra_map h_loc_4814 h_loc_15298 h_loc_5900 coordinate_weight_family image_mem_span

theorem box_probability_space : BoxMeasureSpace := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := exists_local_evaluation_chart_1 Z N e S
  obtain ⟨C₀, D₀, h_le_7551⟩ := graph_coordinates_polynomial_growth Z
  refine ⟨invariant_system_nonempty Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_add_radical p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ^ K / (C * (2 + exists_bounded_radical_certificate p.1) ^ D) := by
      have : 0 < 2 + exists_bounded_radical_certificate p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : Space_1 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ^ K /
          (C * (2 + exists_bounded_radical_certificate p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : Space_1 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ^ K /
          (C * (2 + exists_bounded_radical_certificate p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : Space_1 n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : Space_1 n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : Space_1 n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : Space_1 n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3, hq4⟩ hq
    rw [huniq q.1 tangent_size_one_of_height_axioms q.2 rat_norm_inv_two_le_one hq.1, huniq q.1 tangent_size_one_of_height_axioms (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [FilterLimits.exists_exponent_ratio_bound C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_add_radical p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (h_le_7551 p hp).1
    refine ⟨h2, (h_le_7551 p hp).2.trans h1, ?_⟩
    have weight_difference_bound : 0 < Z.field_tower_derivation_property_of_uniformity a p.1 := by
      have : 0 < 2 + exists_bounded_radical_certificate p.1 := by linarith
      unfold SeparatingFormFamily.field_tower_derivation_property_of_uniformity; positivity
    obtain ⟨t, ρ, hρ, h_loc_758, -⟩ := hloc p hp (Z.field_tower_derivation_property_of_uniformity a p.1) weight_difference_bound h3
    exact ⟨t, h_loc_758⟩

end w_arith.Hyperbolic_1
