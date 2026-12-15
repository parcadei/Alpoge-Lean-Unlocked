module
public import P.UltrascaleParameterBounds_M71440
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.AnalyticMatrixBoundsMono_M00916
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteListCounting

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem dist_sum_le_sum_dist_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem analytic_bounds_weighted_product {w : FlatUltrafilterModel} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → Inv_100 w Γ} {S Λ e : ℝ}
    (h : ∀ l, dist_le_of_observable_family_close (F l) S Λ e) : dist_le_of_observable_family_close (Inv_100.wei_100 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have h_loc_4242 : ∀ l, siegel_uniformization_1 fun o => X o l := fun l =>
    ((joint_iff_marginals_and_independence (E := fun l o => X o l)).mp hX).1 l
  have h_loc_20405 : ∀ l, siegel_uniformization_1 fun o => X' o l := fun l =>
    ((joint_iff_marginals_and_independence (E := fun l o => X' o l)).mp hX').1 l
  have h_loc_12221 : ∀ l, thi_100 (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * int_to_lex_product τ S :=
    fun l => h l _ _ (h_loc_4242 l) (h_loc_20405 l) τ h_le_4907 hτ1 (h_loc_12221 l)
  show dist (Inv_100.evaluate_siegel_family F X) (Inv_100.evaluate_siegel_family F X') ≤ N * e + N * Λ * int_to_lex_product τ S
  unfold Inv_100.evaluate_siegel_family
  refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * int_to_lex_product τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * int_to_lex_product τ S := by simp; ring

theorem finite_residue_estimate_4 {w : FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    dist_le_of_observable_family_close (replicate_siegel_family r (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card σ) with hE
  have h_loc_1940 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : dist_le_of_observable_family_close (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) S 8 E :=
    prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have height_bihomogeneous_le : ∀ l : Fin (r + 1),
      dist_le_of_observable_family_close (Inv_100.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc h_loc_1940
  have hpi := analytic_bounds_weighted_product height_bihomogeneous_le
  have co_mul_vec_eq_map_of_real_mul_vec := analytic_matrix_bounds_map_1 (FiniteIndexData.uniform_fibers_of_equiv (residue_curry_equiv σ r Q)) hpi
  refine analytic_matrix_bounds_mono co_mul_vec_eq_map_of_real_mul_vec (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteListCounting
