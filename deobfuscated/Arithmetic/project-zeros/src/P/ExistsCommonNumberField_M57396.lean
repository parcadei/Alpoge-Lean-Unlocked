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
theorem coefficient_bound_eq_of_relations_eq : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊥ : IterateGrowthBounds Λ M) = 0 := by rw [← IterateGrowthBounds.relation_bot_eq_bot]; exact IterateGrowthBounds.coefficient_bound_eq_zero _
theorem coefficient_bound_top_eq_zero : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊤ : IterateGrowthBounds Λ M) = 0 := by rw [← IterateGrowthBounds.map_top_unit]; exact IterateGrowthBounds.coefficient_bound_eq_zero _
theorem growth_rate_bot_eq_zero : iterate_growth_rate_1 N z (⊥ : IterateGrowthBounds Λ M) = 0 := by simp [iterate_growth_rate_1, single_depth_weight_bot, coefficient_bound_eq_of_relations_eq]
theorem growth_rate_top : iterate_growth_rate_1 N z (⊤ : IterateGrowthBounds Λ M) = ∑ v ∈ N, (z v).mul_volume_ball_le_lintegral_of_circle_average := by simp [iterate_growth_rate_1, estimate_top_eq_projection, coefficient_bound_top_eq_zero]

theorem generator_coefficient_bound_finite (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : (IterateGrowthBounds.gen Λ f 𝔟 h).coefficient_bound_of_algebraic_independence ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (IterateGrowthBounds.generator_bound_le_div f 𝔟 h)

theorem sup_inf_coefficient_bounds_finite (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) : (x ⊔ y).coefficient_bound_of_algebraic_independence ≠ ∞ ∧ (x ⊓ y).coefficient_bound_of_algebraic_independence ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (IterateGrowthBounds.coefficient_bound_add_le x y))

theorem finite_statistic_le_growth_rate (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : finite_model_statistic Λ N z f 𝔟 ≤ iterate_growth_rate_1 N z (IterateGrowthBounds.gen Λ f 𝔟 h) := by
  simp only [finite_model_statistic, iterate_growth_rate_1, IterateGrowthBounds.single_depth_weight_gen]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg)
    (IterateGrowthBounds.generator_bound_le_div (Λ := Λ) f 𝔟 h)]

theorem sum_estimate_le_add_epsilon (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : IterateGrowthBounds Λ M, is_term_conditional_prod x y ≤ δ → ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) x ≤ ∑ v ∈ N, IterateGrowthBounds.estimate_of_single_depth_weight v (z v) y + ε := by
  set S := ∑ v ∈ N, isi_100 (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => matrix_norm_nonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(is_term_conditional_prod x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (IterateGrowthBounds.weight_sub_le_bilinear v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (matrix_norm_nonneg _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem exists_approximate_coefficient_bound (y : IterateGrowthBounds Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : IterateGrowthBounds Λ M, x.coefficient_bound_of_algebraic_independence ≠ ∞ → is_term_conditional_prod x y ≤ δ → y.coefficient_bound_of_algebraic_independence.toReal ≤ x.coefficient_bound_of_algebraic_independence.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.coefficient_bound_of_algebraic_independence.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).coefficient_bound_of_algebraic_independence)]
  have hle := IterateGrowthBounds.bound_of_tendsto u y (ENNReal.ofReal (y.coefficient_bound_of_algebraic_independence.toReal - ε))
    (squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem growth_rate_le_of_controlled_product (y : IterateGrowthBounds Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : IterateGrowthBounds Λ M, x.coefficient_bound_of_algebraic_independence ≠ ∞ → is_term_conditional_prod x y ≤ δ → iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := sum_estimate_le_add_epsilon N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := exists_approximate_coefficient_bound y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [iterate_growth_rate_1]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem exists_common_number_field (f n : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : ∃ (𝔠 : SaturatedSiegelFamilyData M) (hc : 𝔠.polynomial_measure_principle),
    IterateGrowthBounds.gen Λ (f + n) 𝔠 hc = IterateGrowthBounds.gen Λ f 𝔟 h ∧ 𝔠.coefficient_bound_of_algebraic_independence / Λ.Q (f + n) = 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.pull_invariants_and_degree Λ).2.1.2 hc, (IterateGrowthBounds.gen_pull_succ (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.pull_invariants_and_degree Λ).2.2, ← add_assoc, orbit_scale_recurrence, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem normalized_coefficient_approximation (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle),
    is_term_conditional_prod (IterateGrowthBounds.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ x.coefficient_bound_of_algebraic_independence.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, mab_100⟩, hd⟩ := IterateGrowthBounds.integral_polynomial_extension_lemma x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := exists_common_number_field f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, controlled_product_with_indicator_comm]
  exact (IterateGrowthBounds.product_bound_iff _ _ _).2 mab_100

theorem exists_close_model_with_growth_bound (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle),
    is_term_conditional_prod (IterateGrowthBounds.gen Λ f 𝔟 h) x ≤ δ ∧ iterate_growth_rate_1 N z x ≤ finite_model_statistic Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := sum_estimate_le_add_epsilon N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [normalized_coefficient_approximation hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, mab_100, hd⟩
  refine ⟨𝔟, h, mab_100.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((controlled_product_with_indicator_comm _ _).le.trans (mab_100.trans (m.trans (min_le_left _ _))))
  simp only [iterate_growth_rate_1, finite_model_statistic, IterateGrowthBounds.single_depth_weight_gen] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem polynomial_map_contraction {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (a b : IterateGrowthBounds Λ M) :
    is_term_conditional_prod (IterateGrowthBounds.siegel_value_le_of_polynomial_map d a) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d b) ≤ is_term_conditional_prod a b := by
  have h₁ := Con_101.val_mono ((IterateGrowthBounds.siegel_value_le_of_polynomial_map d).mono.le_map_sup a b)
  have h₂ := Con_101.val_mono ((IterateGrowthBounds.siegel_value_le_of_polynomial_map d).mono.map_inf_le a b)
  rw [IterateGrowthBounds.val_siegel_value] at h₁ h₂
  simp only [Con_101.is_term_conditional_prod]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).BoundedFiltration R)
include hz

theorem growth_rate_supermodular (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x + iterate_growth_rate_1 N z y ≤ iterate_growth_rate_1 N z (x ⊔ y) + iterate_growth_rate_1 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_lt_1254 : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := growth_rate_le_of_controlled_product N z (x ⊔ y) h_lt_1254
  obtain ⟨δ₂, h₂, H₂⟩ := growth_rate_le_of_controlled_product N z (x ⊓ y) h_lt_1254
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, nonarchimedean_sum_le_one_mul, adjoin_bound_of_polynomial_relation⟩, ⟨𝔟, hb, nb, pulled_back_operator_condition⟩⟩ :=
    ((exists_close_model_with_growth_bound N z hx h_lt_1254 hδ).and (exists_close_model_with_growth_bound N z hy h_lt_1254 hδ)).exists
  have j := IterateGrowthBounds.gen_union_eq_sup f ha hb ▸ finite_statistic_le_growth_rate (Λ := Λ) N z f (ha.polynomial_matrix_induction_step hb)
  have i := IterateGrowthBounds.gen_eq_inf f ha hb ▸ finite_statistic_le_growth_rate (Λ := Λ) N z f (ha.log_quadratic_bound hb)
  set a := IterateGrowthBounds.gen Λ f 𝔞 ha
  set b := IterateGrowthBounds.gen Λ f 𝔟 hb
  have mab_100 := indicator_product_subadditivity a x b y
  have := controlled_product_nonneg_1 (a ⊔ b) (x ⊔ y)
  have := controlled_product_nonneg_1 (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := sup_inf_coefficient_bounds_finite (generator_coefficient_bound_finite (Λ := Λ) f 𝔞 ha) (generator_coefficient_bound_finite (Λ := Λ) f 𝔟 hb)
  linarith [finite_model_statistic_estimate Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem growth_rate_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := growth_rate_le_of_controlled_product N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, mab_100, hd⟩ := (exists_close_model_with_growth_bound N z hx (half_pos hε) hδ).exists
  have exists_continuous_polynomial_divided_difference := statistic_transport Λ (N := N) d hz f h
  have le := IterateGrowthBounds.transfer_gen_eq d f h ▸
    finite_statistic_le_growth_rate (Λ := Λ) N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) f (𝔟.controlled_indicator_product_1 d h).1
  linarith [H _ (ne_top_of_le_ne_top (generator_coefficient_bound_finite f 𝔟 h) (IterateGrowthBounds.coefficient_bound_transfer_le d _))
    ((polynomial_map_contraction d _ _).trans mab_100)]
end Bounded

theorem residual_value_eq_inf (s : OnePoint K) (y : M.F) (x : IterateGrowthBounds Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s y (Mri_100.algebraic_independent_of_adjoin_eq_top x) = IterateGrowthBounds.estimate_of_single_depth_weight s y x :=
  Mri_100.filtration_degree_residual (single_depth_weight_bot s y) x

theorem continuous_depth_estimate (s : OnePoint K) (x : IterateGrowthBounds Λ M) : Continuous fun y : M.F => IterateGrowthBounds.estimate_of_single_depth_weight s y x := by
  refine (LipschitzWith.of_le_add_mul' (isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top x : TranscendentalParameter Λ M)) fun y y' => ?_).continuous
  rw [← residual_value_eq_inf, ← residual_value_eq_inf]
  linarith [TranscendentalParameter.weight_sub_le_dist_mul_sqrt (Mri_100.algebraic_independent_of_adjoin_eq_top x) s y y']

theorem tendsto_iterate_growth_rate (x : IterateGrowthBounds Λ M) :
    Tendsto (fun A : ℝ≥0 => iterate_growth_rate_1 N (fun v => (z v).prime_weight_bound_of_uniform_estimate A) x) atTop (𝓝 (iterate_growth_rate_1 N z x)) := by
  simp only [iterate_growth_rate_1]
  exact (tendsto_finsetSum _ fun v _ => ((continuous_depth_estimate v x).tendsto (z v)).comp
      (Mri_100.tendsto_filtration_approx (z v))).sub_const _

theorem transported_growth_rate_supermodular (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) (hy : y.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x + iterate_growth_rate_1 N z y ≤ iterate_growth_rate_1 N z (x ⊔ y) + iterate_growth_rate_1 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_iterate_growth_rate N z x).add (tendsto_iterate_growth_rate N z y))
    ((tendsto_iterate_growth_rate N z _).add (tendsto_iterate_growth_rate N z _))
    fun A => growth_rate_supermodular N (fun v => Mri_100.bounded_filtration_truncate (z v) A) hx hy

theorem transported_growth_rate_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (hx : x.coefficient_bound_of_algebraic_independence ≠ ∞) :
    iterate_growth_rate_1 N z x ≤ iterate_growth_rate_1 N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.adjoint_sub_eq_smul_imaginary_unit (y.prime_weight_bound_of_uniform_estimate A) = (d.adjoint_sub_eq_smul_imaginary_unit y).prime_weight_bound_of_uniform_estimate A := Mri_100.transfer_smul_1 _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_iterate_growth_rate N z x) ?_
    fun A => growth_rate_transport N (fun v => Mri_100.bounded_filtration_truncate (z v) A) d hx
  simpa only [clip] using tendsto_iterate_growth_rate N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (IterateGrowthBounds.siegel_value_le_of_polynomial_map d x)

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
