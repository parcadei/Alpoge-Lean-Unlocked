module

public import P.MulLogLeOfIndexLe_M05019
public import P.BoundedParameterSetZero_M46757
public import P.NegMulErrorBound_M48366
public import P.BoundedParameterSetAtZero_M54249
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ContinuousMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem integral_sq_div_le {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.beta_condition
  have h_le_7586 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.inv_sq_pos; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have h_loc_21736 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have eq_zero_of_rat_mul_integral : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg eq_zero_of_rat_mul_integral]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_le_7586, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_le_7586)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def shift_ball_data (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : FiniteSetWithZeroAndFinset where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + linear_approximation_filter
  beta_condition := mul_pos g.beta_condition (Real.exp_pos _)
  inv_sq_pos := g.inv_sq_pos
  scale_eq_4 := g.scale_eq_4

theorem finite_ball_region_eq_1 {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter : ℕ} (exists_compatible_local_transform : kl ≤ i₀) :
    Set.Ioc (shift_ball_data g i₀ kl linear_approximation_filter).β ((shift_ball_data g i₀ kl linear_approximation_filter).β *
      Real.exp ((shift_ball_data g i₀ kl linear_approximation_filter).K * (shift_ball_data g i₀ kl linear_approximation_filter).η)) = finite_ball_region g i₀ kl linear_approximation_filter := by
  unfold finite_ball_region shift_ball_data
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub exists_compatible_local_transform]
  ring

theorem prime_projection_profile_comparison {g : FiniteSetWithZeroAndFinset} {n i₀ kl linear_approximation_filter : ℕ} {ε : ℝ} (exists_compatible_local_transform : kl ≤ i₀) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1 / 10)
    (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊) (h_le_1483 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    profile_comparison n (Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))) (Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (shift_ball_data g i₀ kl linear_approximation_filter).β ((shift_ball_data g i₀ kl linear_approximation_filter).β *
      Real.exp ((shift_ball_data g i₀ kl linear_approximation_filter).K * (shift_ball_data g i₀ kl linear_approximation_filter).η)) → Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [finite_ball_region_eq_1 exists_compatible_local_transform] at hμ
    simp only [Cone.pri_103]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.pri_103]
    split_ifs
    · by_cases h : μ ∈ finite_ball_region g i₀ kl linear_approximation_filter <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.pri_103]
    split_ifs
    · exact measurable_const.indicator (by unfold finite_ball_region; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((shift_ball_data g i₀ kl linear_approximation_filter).K : ℝ) * (shift_ball_data g i₀ kl linear_approximation_filter).η ≤ ε⁻¹ := by
    have hη := g.inv_sq_pos
    have h_le_3447 := g.scale_eq_4
    have h_loc_13060 : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have hlo_200 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have level_ne_one : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have exc_100 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [h_le_1483]
      exact Nat.ceil_lt_add_one (div_nonneg hlo_200 hη.le)
    have nor_101 : (linear_approximation_filter : ℝ) < Real.log 2 / g.η + 1 := by
      rw [h_loc_10353]
      exact Nat.ceil_lt_add_one (div_nonneg h_le_6659 hη.le)
    show ((kl + linear_approximation_filter : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold profile_comparison
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.pri_103 n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (integral_sq_div_le hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem scale_descent_modulus_bound {w : com_125.FlatUltrafilterModel} {sc sc' : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.InvariantPairApproximation sc' q (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))))
    {Z : characteristic_locus → ZMod q} (int_109 : siegel_uniformization_1 Z) : isi_100 (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := hT
  have eval2_smul_of_is_homogeneous := (prime_power_residue_family_condition.FiniteMeasureSum_3.small sc'.T sc'.e h_loc_434 h_loc_6344).1
  have h1 := (abs_le.1 (J.abs_sq_sub_profile_le w int_109)).2
  have h2 := prime_projection_profile_comparison (n := sc'.n) hS.span_mul_vec_le hS.ε_pos hS.epsilon_le_one_div_hundred hS.steps_eq_ceil_log_two hS.reindex_apply_2
  have hΘ := hS.hundred_le_theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.inv_epsilon_le_theta (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : isi_100 (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := matrix_norm_nonneg (J.Y Z)
  nlinarith

theorem rescaled_parameter_bound {w : com_125.FlatUltrafilterModel} {sc sc' : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))))
    (j : NormalizedWeightCoordinates κ m → Fin (m + 1)) (Z : characteristic_locus → ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q' (j α))) (int_109 : ∀ α, siegel_uniformization_1 fun o => Z o α) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.size_sum_le_sum_size _ _).trans ?_
  have hΘ := hS.hundred_le_theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ := hS.kappa_le_theta
  have theta_addition_condition_of_plane_curve : ∀ α : NormalizedWeightCoordinates κ m, isi_100 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [gauss_valuation_smul]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (scale_descent_modulus_bound hS hT hn (K (j α)) (int_109 α)) (matrix_norm_nonneg _) (by linarith)
  have h_le_3811 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_loc_15676 : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have evr_100 : Θ + 1 ≤ 2 * Θ := by linarith
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : NormalizedWeightCoordinates κ m, isi_100 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : NormalizedWeightCoordinates κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right h_le_3811 (by positivity)
    _ ≤ Θ ^ 5 := h_loc_15676

theorem scale_descent_lift_bound {w : com_125.FlatUltrafilterModel} {sc sc' : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))))
    (v : marked_geometric_fiber) (X : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q') (hX : siegel_uniformization_1 X) :
    isi_100 ((siegel_family_of_pair_approximations (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact rescaled_parameter_bound hS hT hn K (fun α => α.2) (fun o => exists_unique_controlled_labelling b (X o))
      ((joint_iff_marginals_and_independence (E := fun α o => exists_unique_controlled_labelling (κ := κ) b (X o) α)).1
        (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b)) X hX)).1
  | none =>
    exact rescaled_parameter_bound hS hT hn K (fun α => Fin.rev α.2) (fun o => bounded_residue_data (X o))
      ((joint_iff_marginals_and_independence (E := fun α o => bounded_residue_data (X o) α)).1
        (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition residue_map_bijective) X hX)).1

end ExtendedRiemannHypothesis_1.Filter.ContinuousMeasure_8
