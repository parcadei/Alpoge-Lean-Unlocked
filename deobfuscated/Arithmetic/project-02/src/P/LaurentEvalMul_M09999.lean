import P.ModelLiftingPrinciples_M83199
import P.LaurentCoefficientBound_M64927
import P.TendstoScaledLaurentSeries_M86612
import P.LaurentDerivativeCoeff_M25060
import P.AevalSmulOfIsHomogeneous_M28618
import P.LaurentEvalMul_M47489
import P.EvalSmulOfHomogeneousTernary_M49650

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

open DifferentialIntegration.archimedean_height_hypothesis.IntegerSet

private theorem eval_nested_aeval {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ laurent_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ laurent_subalgebra ∧ eval_nested_mv_polynomial (aeval W P) s = eval (fun j => eval_nested_mv_polynomial (W j) s) P := by
  let W' : Fin k → laurent_subalgebra := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = laurent_subalgebra.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := affine_eval_eq_nested s hs hs1 (aeval W' P)
  have h3 : (fun i => affine_point_eval s hs hs1 (W' i)) = fun j => eval_nested_mv_polynomial (W j) s :=
    funext fun j => affine_eval_eq_nested s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem eventually_laurent_eval_ne_zero {f : ℂ⸨X⸩} (hf : f ∈ laurent_subalgebra) (eq_zero_of_rat_mul_integral : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), eval_nested_mv_polynomial f s ≠ 0 := by
  have ht := DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.tendsto_scaled_laurent_series hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have eva_108 : f.coeff f.order ≠ 0 := fun h => eq_zero_of_rat_mul_integral (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne eva_108] with s hs h0
  exact hs (by simp only [eval_nested_mv_polynomial] at h0; rw [h0, zero_mul])

private theorem exists_small_nonzero_of_eventually {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, h_le_7763, hs1, det_eq_weight_two_minor⟩

private theorem laurent_eval_mul {a b : ℂ⸨X⸩} (ha : a ∈ laurent_subalgebra) (hb : b ∈ laurent_subalgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : eval_nested_mv_polynomial (a * b) s = eval_nested_mv_polynomial a s * eval_nested_mv_polynomial b s := by
  have := map_mul (affine_point_eval s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [affine_eval_eq_nested, affine_eval_eq_nested, affine_eval_eq_nested] at this

private theorem eval_nested_polynomial_sub {a b : ℂ⸨X⸩} (ha : a ∈ laurent_subalgebra) (hb : b ∈ laurent_subalgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : eval_nested_mv_polynomial (a - b) s = eval_nested_mv_polynomial a s - eval_nested_mv_polynomial b s := by
  have := map_sub (affine_point_eval s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [affine_eval_eq_nested, affine_eval_eq_nested, affine_eval_eq_nested] at this

private theorem eval_nested_pow {a : ℂ⸨X⸩} (ha : a ∈ laurent_subalgebra) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : eval_nested_mv_polynomial (a ^ k) s = eval_nested_mv_polynomial a s ^ k := by
  have := map_pow (affine_point_eval s hs hs1) ⟨a, ha⟩ k
  rwa [affine_eval_eq_nested, affine_eval_eq_nested] at this

private theorem eval_cross_product {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ laurent_subalgebra)
    (wed_100 : ∀ j, v j ∈ laurent_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ laurent_subalgebra) ∧
      (fun j => eval_nested_mv_polynomial ((u ⨯₃ v) j) s) = (fun j => eval_nested_mv_polynomial (u j) s) ⨯₃ (fun j => eval_nested_mv_polynomial (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (wed_100 _)) (mul_mem (hu _) (wed_100 _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [eval_nested_polynomial_sub (mul_mem (hu _) (wed_100 _)) (mul_mem (hu _) (wed_100 _)) hs hs1,
        laurent_eval_mul (hu _) (wed_100 _) hs hs1]

private theorem aeval_option_equiv_left {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem nested_evaluation_zero (s : ℂ) : eval_nested_mv_polynomial 0 s = 0 := by simp [eval_nested_mv_polynomial]

theorem discriminant_principle : discriminant_condition_6 := by
  intro _ h_loc_876 δ a n G H H' x X ρ c y z m hδ hG h_le_3485 hx h_loc_19016 hy hz hyw hzw hc h_subset_83 hH h_le_7456 measure_consistency h_arg_1711 h_loc_14348
  obtain ⟨h_loc_4101, h_loc_24386, h_arg_6477, h_arg_22, h_loc_4251⟩ := h_loc_19016
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at h_loc_14348 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have h_lt_326 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (h_loc_24386 j).2 n hn
  have hyc : y ∈ laurent_subalgebra := laurent_condition_of_coeff_norm_le_one y hyw
  have bounded_integral_weighted_coeff : z ∈ laurent_subalgebra := laurent_condition_of_coeff_norm_le_one z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with h_loc_14994
  have h_cont_42 : ∀ j, W j ∈ laurent_subalgebra := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (h_subset_83 j)
  have h_loc_999 : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ laurent_subalgebra := fun j => by
    have := h_cont_42 j
    rw [mem_laurent_subalgebra_iff] at this ⊢
    exact fun s hs hs1 => DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.laurent_eval_of_summable this hs hs1
  have h_loc_13771 : aeval W G = 0 := by
    rw [h_loc_14994, DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous hG, h_loc_4101, mul_zero]
  have h_le_6042 : y * aeval W H' = z * aeval W H := by
    rw [h_loc_14994, DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous hH,
      DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous h_le_7456]
    linear_combination c ^ n * h_arg_1711
  have h_ne_zero_592 : aeval W H' ≠ 0 := by
    rw [h_loc_14994, DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous h_le_7456]
    exact mul_ne_zero (pow_ne_zero _ hc) measure_consistency
  have h_loc_23650 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [h_loc_14994, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact DifferentialIntegration.archimedean_height_hypothesis.RingFinset.laurent_derivative_mul c (X j)
  have h_loc_13669 : prime_factors_at_chart G W = c ^ (e + 2) • prime_factors_at_chart G X := by
    funext j
    simp only [prime_factors_at_chart, h_loc_14994, Pi.smul_apply, smul_eq_mul]
    rw [DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous (hG.pderiv (i := j))]
    rfl
  have h_loc_20129 : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • prime_factors_at_chart G X := by
    rw [h_loc_23650, h_loc_14994]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, h_loc_4251, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with h_arg_14565
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with h_loc_20177
  have hPQ : ∀ j, P j = σ * prime_factors_at_chart G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * prime_factors_at_chart G W j
    rw [h_loc_20129, h_loc_13669]
    simp only [h_loc_14994, Pi.smul_apply, smul_eq_mul, h_arg_14565]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [h_arg_14565]
  have h_loc_16026 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact h_arg_6477 n hn
    · exact h_lt_326 i n hn
  have h_lt_1048 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_negative_coeff_zero _ _ h_loc_16026 hn
  have h_le_6533 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.coeff_zero_aeval _ _ h_loc_16026]
    simp [(h_loc_24386 i).1]
  have h_loc_10580 : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have h_ne_zero_797 : σ.coeff 0 ≠ 0 := by
    rw [h_le_6533]; exact mul_ne_zero h_arg_22.ne_zero (pow_ne_zero _ h_loc_10580)
  have h_ne_zero_434 : σ ≠ 0 := fun h => h_ne_zero_797 (by rw [h, HahnSeries.coeff_zero])
  have h_loc_6757 : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h_ne_zero_797) (le_of_not_gt fun h => ?_)
    exact h_ne_zero_434 (HahnSeries.coeff_order_eq_zero.mp (h_lt_1048 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (h_loc_24386 j).1
  have h_loc_22605 : eval x G = 0 := by
    have := DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.coeff_zero_aeval G X h_lt_326
    rw [h_loc_4101, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (h_le_3485 ℂ (RingHom.id ℂ) x h_loc_22605 hcon)
  have h_le_7731 : (prime_factors_at_chart G X j).coeff 0 ≠ 0 := by
    have := DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.coeff_zero_aeval (pderiv j G) X h_lt_326
    rw [hfx] at this
    simp only [prime_factors_at_chart]
    rw [this]
    exact hj
  have h_ne_zero_983 : prime_factors_at_chart G W j ≠ 0 := by
    rw [h_loc_13669, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => h_le_7731 (by rw [h, HahnSeries.coeff_zero])
  have h_mem_811 : (prime_factors_at_chart G W j).coeff (prime_factors_at_chart G W j).order ≠ 0 := fun h =>
    h_ne_zero_983 (HahnSeries.coeff_order_eq_zero.mp h)
  have h_ne_107 : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero h_ne_zero_434 h_ne_zero_983
  have h_irred_49 : (P j).order = (prime_factors_at_chart G W j).order := by
    rw [hPQ, HahnSeries.order_mul h_ne_zero_434 h_ne_zero_983, h_loc_6757, zero_add]
  have h_loc_6280 : (P j).coeff (prime_factors_at_chart G W j).order = σ.coeff 0 * (prime_factors_at_chart G W j).coeff (prime_factors_at_chart G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (prime_factors_at_chart G W j)
    rw [h_loc_6757, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_loc_6757, ← hPQ] at this
    exact this
  have h_loc_2946 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h_loc_4468 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h_loc_7771 := (eval_cross_product h_cont_42 h_loc_999 h_loc_2946 h_loc_4468).1
  have h_monic_31 : ∀ k, prime_factors_at_chart G W k ∈ laurent_subalgebra := fun k => (eval_nested_aeval (pderiv k G) h_cont_42 h_loc_2946 h_loc_4468).1
  have h_loc_542 : ∀ k, P k ∈ laurent_subalgebra := fun k => mul_mem (h_loc_7771 k) (pow_mem (h_cont_42 i) e)
  set CompatibleLieCongruences : ℂ → Fin 3 → ℂ := fun s k => eval_nested_mv_polynomial (W k) s with h_arg_8117
  have h_loc_5195 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => eval_nested_mv_polynomial (W k) t)
      (eval_nested_mv_polynomial (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.has_deriv_at_laurent_series (h_cont_42 k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv CompatibleLieCongruences s = fun k => eval_nested_mv_polynomial (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (h_loc_5195 s hs hs1 k).differentiableAt]
    funext k; exact (h_loc_5195 s hs hs1 k).deriv
  have h_lt_607 : DifferentiableOn ℂ CompatibleLieCongruences {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (h_loc_5195 s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have h_loc_24573 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, prime_factors_at_chart G (CompatibleLieCongruences s) k = eval_nested_mv_polynomial (prime_factors_at_chart G W k) s := by
    intro s hs hs1 k
    show aeval (CompatibleLieCongruences s) (pderiv k G) = eval_nested_mv_polynomial (aeval W (pderiv k G)) s
    rw [(eval_nested_aeval (pderiv k G) h_cont_42 hs hs1).2]
    exact aeval_option_equiv_left _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (CompatibleLieCongruences s ⨯₃ deriv CompatibleLieCongruences s) k * CompatibleLieCongruences s i ^ e = eval_nested_mv_polynomial (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (eval_cross_product h_cont_42 h_loc_999 hs hs1).2]
    simp only [h_loc_20177]
    rw [laurent_eval_mul (h_loc_7771 k) (pow_mem (h_cont_42 i) e) hs hs1, eval_nested_pow (h_cont_42 i) e hs hs1]
  have h_loc_15345 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (CompatibleLieCongruences s) G = 0 := by
    intro s hs hs1
    rw [← (eval_nested_aeval G h_cont_42 hs hs1).2, h_loc_13771, nested_evaluation_zero]
  have h_loc_758 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (CompatibleLieCongruences s ⨯₃ deriv CompatibleLieCongruences s) k * CompatibleLieCongruences s i ^ (e + 3 - 3) * prime_factors_at_chart G (CompatibleLieCongruences s) l =
        (CompatibleLieCongruences s ⨯₃ deriv CompatibleLieCongruences s) l * CompatibleLieCongruences s i ^ (e + 3 - 3) * prime_factors_at_chart G (CompatibleLieCongruences s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, h_loc_24573 s hs hs1, h_loc_24573 s hs hs1,
      ← laurent_eval_mul (h_loc_542 k) (h_monic_31 l) hs hs1, ← laurent_eval_mul (h_loc_542 l) (h_monic_31 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (CompatibleLieCongruences s ⨯₃ deriv CompatibleLieCongruences s) j * CompatibleLieCongruences s i ^ (e + 3 - 3) / prime_factors_at_chart G (CompatibleLieCongruences s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have mem_base_of_mem_dvr_localizations := DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.tendsto_scaled_laurent_series (h_loc_542 j) (prime_factors_at_chart G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (h_irred_49 ▸ hn))
    have height_pair_one := DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.tendsto_scaled_laurent_series (h_monic_31 j) (prime_factors_at_chart G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := mem_base_of_mem_dvr_localizations.div height_pair_one h_mem_811
    rw [h_loc_6280, mul_div_cancel_right₀ _ h_mem_811] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, h_loc_24573 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have h_mem_46 : aeval W H' ∈ laurent_subalgebra := (eval_nested_aeval H' h_cont_42 h_loc_2946 h_loc_4468).1
  have h_loc_10250 : aeval W H ∈ laurent_subalgebra := (eval_nested_aeval H h_cont_42 h_loc_2946 h_loc_4468).1
  have h_mem_1983 : DifferentiableOn ℂ (eval_nested_mv_polynomial (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (DifferentialIntegration.archimedean_height_hypothesis.ComplexDifferential.has_deriv_at_laurent_series h_mem_46 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have log_height_linear_family := exists_small_nonzero_of_eventually (eventually_laurent_eval_ne_zero h_mem_46 h_ne_zero_592)
  have h_ne_zero_841 : W i ≠ 0 := by
    simp only [h_loc_14994, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => h_loc_10580 ?_
    rw [← (h_loc_24386 i).1, h, HahnSeries.coeff_zero]
  have h_loc_8593 : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ CompatibleLieCongruences s ≠ 0 := by
    obtain ⟨s, hs, hs1, h_ne_zero_245⟩ := exists_small_nonzero_of_eventually (eventually_laurent_eval_ne_zero (h_cont_42 i) h_ne_zero_841)
    exact ⟨s, hs, hs1, fun h => h_ne_zero_245 (congrFun h i)⟩
  have h_loc_13868 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      eval_nested_mv_polynomial y s * eval (CompatibleLieCongruences s) H' = eval_nested_mv_polynomial z s * eval (CompatibleLieCongruences s) H := by
    intro s hs hs1
    rw [← (eval_nested_aeval H' h_cont_42 hs hs1).2, ← (eval_nested_aeval H h_cont_42 hs hs1).2,
      ← laurent_eval_mul hyc h_mem_46 hs hs1, ← laurent_eval_mul bounded_integral_weighted_coeff h_loc_10250 hs hs1, h_le_6042]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      eval_nested_mv_polynomial (aeval W H') s ≠ 0 → eval_nested_mv_polynomial (aeval W H') t ≠ 0 →
      CompatibleLieCongruences s ≠ 0 → CompatibleLieCongruences t ≠ 0 → CompatibleLieCongruences s ⨯₃ CompatibleLieCongruences t = 0 → s = t := by
    intro s t hs h_loc_7154 ht h_loc_14708 h_loc_3445 h_loc_19600 hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.exists_smul_of_cross_eq_zero_1 hWs hst
    rw [(eval_nested_aeval H' h_cont_42 hs hs1).2] at h_loc_3445
    rw [(eval_nested_aeval H' h_cont_42 ht mem_base_of_mem_dvr_localizations).2] at h_loc_19600
    have e1 := h_loc_13868 s hs hs1
    have e2 := h_loc_13868 t ht mem_base_of_mem_dvr_localizations
    have aev_102 : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (CompatibleLieCongruences t) Q = τ ^ n * eval (CompatibleLieCongruences s) Q := by
      intro Q hQ
      rw [hτ, ← aeval_option_equiv_left, ← aeval_option_equiv_left,
        DifferentialIntegration.archimedean_height_hypothesis.Homogeneous_1.aeval_smul_of_is_homogeneous hQ]
    rw [aev_102 H' h_le_7456, aev_102 H hH] at e2
    rw [aev_102 H' h_le_7456] at h_loc_19600
    have h_ne_zero_165 : τ ^ n ≠ 0 := left_ne_zero_of_mul h_loc_19600
    have spe_100 : eval_nested_mv_polynomial y t * eval (CompatibleLieCongruences s) H' = eval_nested_mv_polynomial z t * eval (CompatibleLieCongruences s) H := by
      apply mul_left_cancel₀ h_ne_zero_165
      linear_combination e2
    refine DifferentialIntegration.archimedean_height_hypothesis.IntSum.laurent_coefficient_bound hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs h_loc_7154 ht h_loc_14708 ?_
    apply mul_right_cancel₀ h_loc_3445
    change eval_nested_mv_polynomial y s * eval_nested_mv_polynomial z t * _ = eval_nested_mv_polynomial y t * eval_nested_mv_polynomial z s * _
    linear_combination eval_nested_mv_polynomial z t * e1 - eval_nested_mv_polynomial z s * spe_100
  have hb := DifferentialIntegration.archimedean_height_hypothesis.AnalyticDerivative_8.smooth_form_chart_estimate (e + 3) hδ G hG h_le_3485 m hm h_loc_14348 CompatibleLieCongruences h_lt_607
    h_loc_15345 h_loc_8593 i (σ.coeff 0) h_loc_758 j hlim (eval_nested_mv_polynomial (aeval W H')) h_mem_1983 log_height_linear_family hinj h_loc_876
  rw [h_le_6533, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have tan_101 : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have rat_norm_inv_two_le_one : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
