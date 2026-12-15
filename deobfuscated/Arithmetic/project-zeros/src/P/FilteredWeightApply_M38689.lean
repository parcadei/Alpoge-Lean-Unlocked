module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.BoundedParameterSetAtZero_M54249
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ProfileComparisonSelfLe_M45505
public import P.DisjointOfIndexNe_M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

theorem bilinear_form_independent_of_sample {Γ : Type} [Fintype Γ] (u v : Inv_100 w Γ) (X X' : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    matrix_family_bilinear_form (u.Y X) (v.Y X) = matrix_family_bilinear_form (u.Y X') (v.Y X') := by
  have h1 := norm_add_sq_1 (u.Y X) (v.Y X)
  have h2 := norm_add_sq_1 (u.Y X') (v.Y X')
  have e1 := FiniteIndexData.int_108 u X X' hX hX'
  have e2 := FiniteIndexData.int_108 v X X' hX hX'
  have spe_100 : isi_100 (u.Y X ⊞₂ v.Y X) = isi_100 (u.Y X' ⊞₂ v.Y X') := FiniteIndexData.int_108 (Inv_100.combine_siegel_families u v) X X' hX hX'
  rw [e1, e2, spe_100] at h1
  linarith

theorem filtered_weight_apply {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i') :
    normalized_ball_weight g i₀ kl linear_approximation_filter α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold normalized_ball_weight
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.tendsto_centered_value_log i := fun h => Set.disjoint_left.1 (g.disjoint_of_index_ne hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem normalized_ball_weight_le_one {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) (j : ℕ) (μ : ℝ) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.tendsto_centered_value_log i'
  · obtain ⟨i', h⟩ := hμ
    rw [filtered_weight_apply i₀ kl linear_approximation_filter α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : normalized_ball_weight g i₀ kl linear_approximation_filter α j μ = 0 := by
      unfold normalized_ball_weight
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem normalized_eq_zero_of_le {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α j μ = 0 := by
  unfold normalized_ball_weight
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem measurable_normalized {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) (j : ℕ) :
    Measurable (normalized_ball_weight g i₀ kl linear_approximation_filter α j) := by
  unfold normalized_ball_weight
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def truncate_ball_data (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : FiniteSetWithZeroAndFinset where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + linear_approximation_filter
  beta_condition := mul_pos g.beta_condition (Real.exp_pos _)
  inv_sq_pos := g.inv_sq_pos
  scale_eq_4 := g.scale_eq_4

theorem shifted_grid_interval_eq (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter i : ℕ) :
    (truncate_ball_data g i₀ kl linear_approximation_filter).tendsto_centered_value_log i = g.tendsto_centered_value_log (i + (i₀ - kl)) := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log truncate_ball_data
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem normalized_ball_weight_bound {g : FiniteSetWithZeroAndFinset} {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (exists_compatible_local_transform : kl ≤ i₀) (α : NormalizedWeightCoordinates κ m) :
    (truncate_ball_data g i₀ kl linear_approximation_filter).is_ball_bound (normalized_ball_weight g i₀ kl linear_approximation_filter α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [shifted_grid_interval_eq] at hμ hμ'
    rw [filtered_weight_apply i₀ kl linear_approximation_filter α j _ hμ, filtered_weight_apply i₀ kl linear_approximation_filter α j _ hμ']
  · unfold normalized_ball_weight
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + linear_approximation_filter
        omega)
      rwa [shifted_grid_interval_eq, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem logarithmic_ball_cutoff_estimate {g : FiniteSetWithZeroAndFinset} {κ m n : ℕ} {i₀ kl linear_approximation_filter : ℕ} {ε : ℝ} (α : NormalizedWeightCoordinates κ m) (hmn : m ≤ n)
    (exists_compatible_local_transform : kl ≤ i₀) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1 / 10) (h_loc_10353 : linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊)
    (h_le_1483 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    profile_comparison n (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α) ≤ m * ε⁻¹ := by
  have trace_bound_of_entry_bounds : profile_comparison n (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α) =
      profile_comparison m (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α) := by
    unfold profile_comparison
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [normalized_eq_zero_of_le i₀ kl linear_approximation_filter α hj']
  rw [trace_bound_of_entry_bounds]
  refine (profile_comparison_self_le_2 (normalized_ball_weight_bound i₀ kl linear_approximation_filter exists_compatible_local_transform α) (normalized_ball_weight_le_one i₀ kl linear_approximation_filter α)
    (measurable_normalized i₀ kl linear_approximation_filter α)).trans ?_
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
  have hK : ((truncate_ball_data g i₀ kl linear_approximation_filter).K : ℝ) * (truncate_ball_data g i₀ kl linear_approximation_filter).η ≤ ε⁻¹ := by
    show ((kl + linear_approximation_filter : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem approximation_family_estimate {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ}
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α))
    (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (hB : siegel_uniformization_1 B) :
    isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := hT
  have eval2_smul_of_is_homogeneous := (prime_power_residue_family_condition.FiniteMeasureSum_3.small sc.T sc.e h_loc_434 h_loc_6344).1
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => B ω α)).1 hB
  have h_mem_952 : ∀ α, (J α).Y (fun o => B o α) ∈ parameter_fiber_set w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B) ^ 2 =
      ∑ α, isi_100 ((J α).Y fun o => B o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
  have hΘ := hS.hundred_le_theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ := hS.kappa_le_theta
  have hmn : m ≤ sc.n := hS.index_le_radius.trans hS.r_le_n
  have theta_addition_condition_of_plane_curve : ∀ α : NormalizedWeightCoordinates κ m, isi_100 ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).abs_sq_sub_profile_le w (hBc.1 α))).2
    have h2 := logarithmic_ball_cutoff_estimate (n := sc.n) α hmn hS.span_mul_vec_le hS.ε_pos hS.epsilon_le_one_div_hundred hS.steps_eq_ceil_log_two hS.reindex_apply_2
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.inv_epsilon_le_theta (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : NormalizedWeightCoordinates κ m, isi_100 ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_le_3811 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_loc_15676 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have h_le_3767 : 0 ≤ Θ := by linarith
      gcongr
    have iterate_two_pow_le_ack : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have iterate_ack_le_higher_ack : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at iterate_two_pow_le_ack; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := iterate_ack_le_higher_ack
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right h_le_3811 (by positivity)).trans h_loc_15676)
  have h0 := matrix_norm_nonneg ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem residue_error_four_le_five (sc : RationalUltrascale) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_loc_4888 : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_4888 (by norm_num)
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = prime_power_residue_family_condition.neg_mul_error_bound sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_add adj_101]
    norm_num
  rw [hsplit]
  have h_lt_1240 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    positivity
  nlinarith

end ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure
