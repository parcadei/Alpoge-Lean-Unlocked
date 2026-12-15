module

public import P.MulLogLeOfIndexLe_M05019
public import P.ExponentLeSumExponentOfInjective_M36862
public import P.NormEqDistZero_M58172
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularDistribution_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

private theorem exceptional_region_eq_filter_region (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) :
    ExceptionalIntervals.finite_ball_region g i₀ kl linear_approximation_filter = ExtendedRiemannHypothesis_1.Filter.finite_ball_region g i₀ kl linear_approximation_filter := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.inv_sq_pos.le)) g.beta_condition.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + linear_approximation_filter)
  unfold ExceptionalIntervals.finite_ball_region ExtendedRiemannHypothesis_1.Filter.finite_ball_region
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem siegel_family_sum_norm_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, Inv_100 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : characteristic_locus → Γ α), siegel_uniformization_1 Z → isi_100 ((Y α).Y Z) ≤ F) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) :
    isi_100 ((Inv_100.wei_100 fun α => Inv_100.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.norm_sum_character_le _ _).trans ?_
  have h_loc_2770 := ((joint_iff_marginals_and_independence (E := fun α o => X o α)).mp hX).1
  calc ∑ α, isi_100 (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [gauss_valuation_smul]
        exact mul_le_mul (hc α) (hY α _ (h_loc_2770 α)) (matrix_norm_nonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem exponent_le_sum_exponent_of_injective (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem residue_family_fiber_bound {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) {F : ℝ}
    (blo_104 : ∀ i (Z : characteristic_locus → ZMod (Q i)), siegel_uniformization_1 Z → isi_100 ((J i).Y Z) ≤ F) (v : marked_geometric_fiber)
    (X : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (hX : siegel_uniformization_1 X) :
    isi_100 ((siegel_family_of_pair_approximations (κ := κ) J v).Y X) ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact siegel_family_sum_norm_bound (fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => exponent_le_sum_exponent_of_injective m α.2) (fun α Z int_109 => blo_104 α.2 Z int_109) (fun o => exists_unique_controlled_labelling b (X o))
      (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b)) X hX)
  | none =>
    exact siegel_family_sum_norm_bound (fun α : NormalizedWeightCoordinates κ m => (J (Fin.rev α.2)).toEquivariantApproximation.toInv_100)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => exponent_le_sum_exponent_of_injective m α.2)
      (fun α Z int_109 => blo_104 (Fin.rev α.2) Z int_109) (fun o => bounded_residue_data (X o))
      (FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition residue_map_bijective) X hX)

private theorem observable_norm_sq_le_profile_add {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    isi_100 (J.Y X) ^ 2 ≤ profile_comparison sc.n a a + 100 := by
  have h := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hX
  obtain ⟨pol_110, -, he⟩ := hT
  have h_loc_18580 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) pol_110
  have h_le_8034 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) pol_110
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h_le_8034 (by norm_num)
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 h_loc_18580.le
      _ = 1 := inv_mul_cancel₀ h_loc_18580.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem residue_scale_transfer {w : com_125.FlatUltrafilterModel} {sc sc' : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl linear_approximation_filter : ℕ} (hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter) (hT' : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))))
    (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q') (hB : siegel_uniformization_1 B) :
    isi_100 ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.hundred_le_theta
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_lt_46 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
  have h_loc_3952 : profile_comparison sc'.n (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)))
      (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.prime_projection_profile_comparison (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.span_mul_vec_le
      hS.ε_pos hS.epsilon_le_one_div_hundred hS.steps_eq_ceil_log_two hS.reindex_apply_2
    rw [exceptional_region_eq_filter_region] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.inv_epsilon_le_theta (inv_nonneg.mpr hS.ε_pos.le) h_le_3767
  have hK : ∀ i (Z : characteristic_locus → ZMod (Q' i)), siegel_uniformization_1 Z → isi_100 ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z int_109
    have h := observable_norm_sq_le_profile_add hT' (K i) int_109
    have h0 := matrix_norm_nonneg ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q'), siegel_uniformization_1 X → isi_100 ((siegel_family_of_pair_approximations (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (residue_family_fiber_bound K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.siegel_average_integral_bound h_lt_46 R' (fun v => siegel_family_of_pair_approximations (κ := κ) K v) hH B hB
  have h_loc_11894 : isi_100 ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) ≤ isi_100 ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).Y B) :=
    ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.local_mean_square_le _ hB.1 ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).fix B hB)
  have h_loc_19667 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have h_le_4227 : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have abv_100 : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have h_le_1350 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right h_le_1350 (by linarith)
  linarith

end ExtendedRiemannHypothesis_1.Filter.ModularDistribution_3
