module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
public import P.SiegelUniformizationCoordinate_M48199
public import P.RankPreservingEvaluationBound_M62856
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularFilterBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem filtration_level_smul {w : com_125.FlatUltrafilterModel} {u : w.A.M.F} {R : ℝ} (hu : filtration_level_condition u R) (t : ℝ≥0) :
    filtration_level_condition (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [MetricCone.nnreal_zero_smul, NNReal.coe_zero, zero_mul]
    exact WeightFiltrationSplitting.zero_mem_filtration_zero
  · have exc_101 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Mri_100.smul_step_bounds ht, neg_div, mul_div_cancel_left₀ _ exc_101.ne']
      exact h1
    · rw [Mri_100.smul_step_bounds ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ exc_101, mul_comm]
      exact ha

private theorem weighted_invariant_pair_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : padic_coefficient_condition g) :
    FiniteIndexData.wit_102 (Inv_100.smul c (FiniteIndexData.exi_108 g hg (Inv_100.wei_100 fun α => Inv_100.smul (wt α) (J α).toEquivariantApproximation.toInv_100)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have h_loc_9987 : siegel_uniformization_1 fun o => g (X o) := FiniteIndexData.uniformization_comp_1 hg X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => g (X o) α := com_125.siegel_uniformization_coordinate_3 (X := fun α o => g (X o) α) h_loc_9987
  choose u hu hd using fun α => (J α).toEquivariantApproximation.approx _ (h_loc_2770 α)
  refine ⟨c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have height_bound_scaled_monomial : filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      relation_finset_sum (r := fun x a => filtration_level_condition x a) WeightFiltrationSplitting.zero_mem_filtration_zero
        (fun x a y b hx hy => hx.box hy) (fun α _ => filtration_level_smul (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hlo_118 : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (filtration_level_smul height_bound_scaled_monomial c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • u α))
      (c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [MetricCone.dist_smul_smul_1]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • u α)) (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := dist_finset_sum_le_sum_dist_1 _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MetricCone.dist_smul_smul_1]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem exists_uniform_residue_scale_exponent : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (v : marked_geometric_fiber),
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (siegel_family_of_pair_approximations (κ := κ) J v)) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ theta_pow_le_scale_1 κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_3822 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.log_terms_le_fractional_powers.1.1
  have he0 : 0 < sc.e := sc.ramification_index_pos
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have h_le_363 : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul h_loc_6687 (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this h_loc_10017 hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have h_loc_8932 : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ bounded_weighted_family_estimate v := (bounded_weighted_family_estimate v).2
  have hwt : ∀ α : NormalizedWeightCoordinates κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have key : FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (siegel_family_of_pair_approximations (κ := κ) J v))
      (bounded_weighted_family_estimate v * (Fintype.card (NormalizedWeightCoordinates κ m) * (m : ℝ≥0) * sc.G)) (bounded_weighted_family_estimate v * (Fintype.card (NormalizedWeightCoordinates κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact weighted_invariant_pair_bound (Γ := has_bounded_valuation_representation (κ := κ) Q) (fun α : NormalizedWeightCoordinates κ m => J (Fin.rev α.2)) _ _ hwt _ bounded_residue_data
        (precomp_bijective_preserves_fiber_condition residue_map_bijective)
    | some b =>
      exact weighted_invariant_pair_bound (Γ := has_bounded_valuation_representation (κ := κ) Q) (fun α : NormalizedWeightCoordinates κ m => J α.2) _ _ hwt _ (exists_unique_controlled_labelling b)
        (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b))
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have hne_106 : 0 ≤ sc.G := by linarith
  have hR' : bounded_weighted_family_estimate v * (Fintype.card (NormalizedWeightCoordinates κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ h_ne_zero_1094]
    have h1 : (bounded_weighted_family_estimate v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (h_le_363.trans hle_120) hne_106
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (bounded_weighted_family_estimate v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have hle_121 : bounded_weighted_family_estimate v * (Fintype.card (NormalizedWeightCoordinates κ m) * (m : ℝ≥0) * sc.e) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    rw [hcard]
    have h1 : (bounded_weighted_family_estimate v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have adj_101 : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul h_le_363 he he0.le adj_101.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg adj_101.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans hle_121⟩

end ExtendedRiemannHypothesis_1.Filter.ModularFilterBounds
