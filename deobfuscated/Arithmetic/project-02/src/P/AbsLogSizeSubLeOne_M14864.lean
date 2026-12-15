import P.ExistsNearbyNonroot_M68002

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace FiniteTypeMeasure_1

theorem abs_log_size_sub_le_one {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < exists_bounded_radical_certificate w) (h : 16 * exists_bounded_radical_certificate (v - w) ≤ exists_bounded_radical_certificate w) :
    |Real.log (exists_bounded_radical_certificate v) - Real.log (exists_bounded_radical_certificate w)| ≤ 1 := by
  have h1 : exists_bounded_radical_certificate v ≤ 2 * exists_bounded_radical_certificate w + 2 * exists_bounded_radical_certificate (v - w) := by simpa using radical_bound_add_le w (v - w)
  have h2 : exists_bounded_radical_certificate w ≤ 2 * exists_bounded_radical_certificate v + 2 * exists_bounded_radical_certificate (v - w) := by
    have e : exists_bounded_radical_certificate ((-1 : ℂ) • (v - w)) = exists_bounded_radical_certificate (v - w) := by simp only [quadratic_value_smul_eq_sq_mul, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using radical_bound_add_le v ((-1 : ℂ) • (v - w))
  have wed_100 : 0 < exists_bounded_radical_certificate v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw wed_100 (by linarith)], key wed_100 hw (by linarith)⟩

end FiniteTypeMeasure_1

theorem analytic_differentiation_condition_5 : analytic_differentiability_condition_16 := by
  rintro - sh field_tower_derivation_property_of_uniformity fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := exists_power_le_mul_norm_sq fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := exists_uniform_differentiable_family_bound sh field_tower_derivation_property_of_uniformity hU hW
  obtain ⟨K, hK, h_le_1590⟩ := exists_minor_pow_bound U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, h_le_5738⟩ := exists_minor_pow_bound U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have first_period_eq : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, h_loc_23842⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * tangent_minor_cross_identity U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨h_arg_4612, h_arg_12335⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < tangent_minor_cross_identity U.Δ ξ := (minor_pos_iff_eval_ne_zero _ _).2 (h_arg_12335 ▸ hU.2.1 _ h_arg_4612)
  have hrc : r ≤ c * tangent_minor_cross_identity U.Δ ξ := by
    calc r ≤ d * (K * tangent_minor_cross_identity U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (h_le_1590 ξ) hd.le)
      _ = d * K * tangent_minor_cross_identity U.Δ ξ := by ring
      _ ≤ c * tangent_minor_cross_identity U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * tangent_minor_cross_identity U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * tangent_minor_cross_identity U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ h_arg_4612).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ h_arg_4612).1
  refine FiniteTypeMeasure_1.abs_log_size_sub_le_one hpos ?_
  have hei_109 : tangent_minor_cross_identity U.Δ ξ ^ a ≤ A * sq_le_sum_norm_pow_sq W (σ ξ) := by simpa only [h_arg_12335] using ha _ h_arg_4612
  have h_diff_20 : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le first_period_eq]
  calc 16 * exists_bounded_radical_certificate ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * tangent_minor_cross_identity U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((quadratic_sum_le_card_mul_norm_sq _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * tangent_minor_cross_identity U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * sq_le_sum_norm_pow_sq W (σ ξ))) := by
        gcongr
        exact (h_le_5738 ξ).trans (by gcongr)
    _ = d ^ 2 * M * sq_le_sum_norm_pow_sq W (σ ξ) := by ring
    _ ≤ sq_le_sum_norm_pow_sq W (σ ξ) := mul_le_of_le_one_left hpos.le h_diff_20

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
