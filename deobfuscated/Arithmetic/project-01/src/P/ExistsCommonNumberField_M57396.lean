module

public import P.DerivationComplementOfBracket_M78807
public import P.FiltrationDegreeResidual_M68759

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
namespace PolynomialIntegration_1
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : IterateGrowthBounds Λ M} {ε δ : ℝ}

def iterate_growth_rate_1 (x : IterateGrowthBounds Λ M) : ℝ := ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) x - x.coefficient_bound_of_algebraic_independence.toReal

theorem single_depth_weight_bot (s : OnePoint K) (y : M.F) : IterateGrowthBounds.estimate_of_single_depth_weight s y (⊥ : IterateGrowthBounds Λ M) = 0 := by
  rw [← IterateGrowthBounds.relation_bot_eq_bot, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_bot, bilinear_form_zero_left]
theorem estimate_top_eq_projection (s : OnePoint K) (y : M.F) : IterateGrowthBounds.estimate_of_single_depth_weight s y (⊤ : IterateGrowthBounds Λ M) = y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
theorem coefficient_bound_eq_of_relations_eq : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊥ : IterateGrowthBounds Λ M) = 0 := by rw [← IterateGrowthBounds.relation_bot_eq_bot, IterateGrowthBounds.coefficient_bound_eq_zero]
theorem coefficient_bound_top_eq_zero : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊤ : IterateGrowthBounds Λ M) = 0 := by rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.coefficient_bound_eq_zero]
theorem growth_rate_bot_eq_zero : iterate_growth_rate_1 N z (⊥ : IterateGrowthBounds Λ M) = 0 := by simp [iterate_growth_rate_1, single_depth_weight_bot, coefficient_bound_eq_of_relations_eq]
theorem growth_rate_top : iterate_growth_rate_1 N z (⊤ : IterateGrowthBounds Λ M) = ∑ v ∈ N, (z v).mul_volume_ball_le_lintegral_of_circle_average := by simp [iterate_growth_rate_1, estimate_top_eq_projection, coefficient_bound_top_eq_zero]

theorem generator_coefficient_bound_finite (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : (IterateGrowthBounds.gen Λ f 𝔟 h).coefficient_bound_of_algebraic_independence ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (IterateGrowthBounds.generator_bound_le_div f 𝔟 h)

theorem sup_inf_coefficient_bounds_finite (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) : (x ⊔ y).coefficient_bound_of_algebraic_independence ≠ ∞ ∧ (x ⊓ y).coefficient_bound_of_algebraic_independence ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (IterateGrowthBounds.coefficient_bound_add_le x y))

theorem finite_statistic_le_growth_rate (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : finite_model_statistic Λ N z f 𝔟 ≤ iterate_growth_rate_1 N z (IterateGrowthBounds.gen Λ f 𝔟 h) := by
  simp only [finite_model_statistic, iterate_growth_rate_1, IterateGrowthBounds.single_depth_weight_gen]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg)
    (IterateGrowthBounds.generator_bound_le_div f 𝔟 h)) _

theorem sum_estimate_le_add_epsilon (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : IterateGrowthBounds Λ M, is_term_conditional_prod x y ≤ δ → ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) x ≤ ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, isi_100 (z v) := Finset.sum_nonneg fun v _ => matrix_norm_nonneg _
  refine ⟨(ε / (∑ v ∈ N, isi_100 (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (IterateGrowthBounds.estimate_of_single_depth_weight v (z v) x - IterateGrowthBounds.estimate_of_single_depth_weight v (z v) y) ≤ ∑ v ∈ N, isi_100 (z v) * √(is_term_conditional_prod x y) :=
    Finset.sum_le_sum fun v _ => IterateGrowthBounds.weight_sub_le_bilinear v (z v) x y
  have h₂ : √(is_term_conditional_prod x y) ≤ ε / (∑ v ∈ N, isi_100 (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (is_term_conditional_prod x y)]

theorem exists_approximate_coefficient_bound (y : IterateGrowthBounds Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : IterateGrowthBounds Λ M, x.coefficient_bound_of_algebraic_independence ≠ ∞ → is_term_conditional_prod x y ≤ δ → y.coefficient_bound_of_algebraic_independence.toReal ≤ x.coefficient_bound_of_algebraic_independence.toReal + ε := by
  by_contra! reduction_of_canonical_height_hypotheses
  choose x fin mab_100 lt using fun n : ℕ => reduction_of_canonical_height_hypotheses (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.coefficient_bound_of_algebraic_independence ≤ ENNReal.ofReal (y.coefficient_bound_of_algebraic_independence.toReal - ε) :=
    IterateGrowthBounds.bound_of_tendsto x y _ (squeeze_zero (fun _ => controlled_product_nonneg_1 _ _) mab_100 tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).coefficient_bound_of_algebraic_independence)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).coefficient_bound_of_algebraic_independence)]) le
  linarith

theorem growth_rate_le_of_controlled_product (y : IterateGrowthBounds Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : IterateGrowthBounds Λ M, x.coefficient_bound_of_algebraic_independence ≠ ∞ → is_term_conditional_prod x y ≤ δ → iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_estimate_le_add_epsilon (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := exists_approximate_coefficient_bound y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [iterate_growth_rate_1]
  linarith

theorem normalized_coefficient_approximation (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle),
    is_term_conditional_prod (IterateGrowthBounds.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ x.coefficient_bound_of_algebraic_independence.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, mab_100, con_105⟩ := x.integral_polynomial_extension_lemma hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, mab_100.1, controlled_product_with_indicator_comm x _ ▸ (IterateGrowthBounds.product_bound_iff _ _ ε).2 mab_100.2, con_105⟩ ?_⟩
  rintro f - ⟨𝔠, h, mab_100, con_105⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull_invariants_and_degree Λ).2.1.2 h, by rwa [IterateGrowthBounds.gen_pull_succ], con_105.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull_invariants_and_degree Λ).2.2, orbit_scale_recurrence, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem exists_close_model_with_growth_bound (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle),
    is_term_conditional_prod (IterateGrowthBounds.gen Λ f 𝔟 h) x ≤ δ ∧ iterate_growth_rate_1 N z x ≤ finite_model_statistic Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_estimate_le_add_epsilon (Λ := Λ) N z (half_pos hε)
  filter_upwards [normalized_coefficient_approximation hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, mab_100, con_105⟩
  refine ⟨𝔟, h, mab_100.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (controlled_product_with_indicator_comm x _ ▸ mab_100.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [IterateGrowthBounds.single_depth_weight_gen] at this
  simp only [iterate_growth_rate_1, finite_model_statistic]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).BoundedFiltration R)
include hz

theorem growth_rate_supermodular (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x + iterate_growth_rate_1 N z y ≤ iterate_growth_rate_1 N z (x ⊔ y) + iterate_growth_rate_1 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := growth_rate_le_of_controlled_product N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := growth_rate_le_of_controlled_product N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, mab_100, low⟩, h_loc_9128, h', valuation_aeval_lt_one_iff_specialize, relation_of_vanishing_specialization⟩ :=
    ((exists_close_model_with_growth_bound N z hx hε' hδ).and (exists_close_model_with_growth_bound N z hy hε' hδ)).exists
  have exists_eval_growth_lipschitz := indicator_product_subadditivity (IterateGrowthBounds.gen Λ f 𝔟 h) x (IterateGrowthBounds.gen Λ f h_loc_9128 h') y
  rw [← IterateGrowthBounds.gen_union_eq_sup, ← IterateGrowthBounds.gen_eq_inf] at exists_eval_growth_lipschitz
  have := sup _ (generator_coefficient_bound_finite f _ (h.polynomial_matrix_induction_step h'))
    (by linarith [min_le_left δ₁ δ₂, controlled_product_nonneg_1 (IterateGrowthBounds.gen Λ f _ (h.log_quadratic_bound h')) (x ⊓ y)])
  have := inf _ (generator_coefficient_bound_finite f _ (h.log_quadratic_bound h'))
    (by linarith [min_le_right δ₁ δ₂, controlled_product_nonneg_1 (IterateGrowthBounds.gen Λ f _ (h.polynomial_matrix_induction_step h')) (x ⊔ y)])
  linarith [finite_model_statistic_estimate Λ (N := N) hz f h h', finite_statistic_le_growth_rate (Λ := Λ) N z f (h.polynomial_matrix_induction_step h'),
    finite_statistic_le_growth_rate (Λ := Λ) N z f (h.log_quadratic_bound h')]

theorem growth_rate_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, eventually_cone_projection_mem⟩ := growth_rate_le_of_controlled_product N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, mab_100, low⟩ := (exists_close_model_with_growth_bound N z hx (half_pos hε) hδ).exists
  have exists_eval_growth_lipschitz := controlled_product_le_of_monotone_val_preserving (IterateGrowthBounds.siegel_value_le_of_polynomial_map (Λ := Λ) d).monotone (IterateGrowthBounds.val_siegel_value d) (IterateGrowthBounds.gen Λ f 𝔟 h) x
  rw [IterateGrowthBounds.transfer_gen_eq] at exists_eval_growth_lipschitz
  linarith [eventually_cone_projection_mem _ (generator_coefficient_bound_finite f _ _) (exists_eval_growth_lipschitz.trans mab_100), statistic_transport Λ (N := N) d hz f h,
    finite_statistic_le_growth_rate (Λ := Λ) N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) f (𝔟.controlled_indicator_product_1 d h).1]
end Bounded

theorem residual_value_eq_inf (s : OnePoint K) (y : M.F) (x : IterateGrowthBounds Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s y (Mri_100.algebraic_independent_of_adjoin_eq_top x) = IterateGrowthBounds.estimate_of_single_depth_weight s y x :=
  Mri_100.filtration_degree_residual (single_depth_weight_bot s y) x

theorem continuous_depth_estimate (s : OnePoint K) (x : IterateGrowthBounds Λ M) : Continuous fun y : M.F => IterateGrowthBounds.estimate_of_single_depth_weight s y x := by
  refine (LipschitzWith.of_le_add_mul' (isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x)) fun y y' => ?_).continuous
  have := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (Mri_100.algebraic_independent_of_adjoin_eq_top x) s y y'
  rw [residual_value_eq_inf, residual_value_eq_inf] at this
  linarith

theorem tendsto_iterate_growth_rate (x : IterateGrowthBounds Λ M) :
    Tendsto (fun A : ℝ≥0 => iterate_growth_rate_1 N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) x) atTop (𝓝 (iterate_growth_rate_1 N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_depth_estimate v x).tendsto _).comp (z v).tendsto_filtration_approx).sub_const _

theorem transported_growth_rate_supermodular (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x + iterate_growth_rate_1 N z y ≤ iterate_growth_rate_1 N z (x ⊔ y) + iterate_growth_rate_1 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_iterate_growth_rate N z x).add (tendsto_iterate_growth_rate N z y))
    ((tendsto_iterate_growth_rate N z _).add (tendsto_iterate_growth_rate N z _))
    fun A => growth_rate_supermodular N (fun v => (z v).bounded_filtration_truncate A) hx hy

theorem transported_growth_rate_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_iterate_growth_rate N z x) (tendsto_iterate_growth_rate N _ _) fun A => ?_
  simpa only [Fin_101.MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit, Mri_100.transfer_smul_1] using
    growth_rate_transport N (fun v => (z v).bounded_filtration_truncate A) d hx

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
