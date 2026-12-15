module

public import P.RationalUltrascale_M24752
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.DistResidueMapLe_M30227
public import P.ExistsUniformWeightPowerBound_M38826
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.FiniteWeightedFiberBound_M01786
public import P.ConeSumLeAdd_M07095
public import P.SiegelUniformizationCoordinate_M48199
public import P.LogarithmicGrowthEstimate_M24400
public import P.DistFinsetSumCharacterLe_M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem uniform_residue_card_bound {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.hol_101 (1 / 8) fun P =>
      ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
        (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X α)) ω) ≤ sc.τ) →
        dist (w.A.map_105 P (w.invariant_approximation_element J X)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with h_arg_2983
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 := h_loc_6344.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hle_120
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have h_loc_18177 : w.invariant_approximation_element J X = 0 := by
      unfold FlatUltrafilterModel.invariant_approximation_element prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    have analytic_geometry : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) = 0 := by
      unfold prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    have lie_103 : (N : ℝ) = 0 := by simp [h_arg_2983, Fintype.card_eq_zero]
    rw [h_loc_18177, analytic_geometry, lie_103]
    have h1 : dist (w.A.map_105 P 0) 0 = isi_100 (w.A.map_105 P 0) := rfl
    have h2 : isi_100 (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, DenseRationalPlaceSystem.integrality_test_map_residue, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_le_7522 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_loc_6344 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_loc_18399 : 10 * (N : ℝ) ≤ sc.G := hN.trans hle_120
  have h_loc_2770 : ∀ α, siegel_uniformization_1 (X α) := siegel_uniformization_coordinate_3 hX
  obtain ⟨-, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_loc_2770 α)) (fun α _ => (J α).approx _ (h_loc_2770 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (logarithmic_growth_estimate_1 hG he he1 hN1 h_loc_18399 sc.bound_trans_eq)
  simp only [one_smul] at hcomm
  have h_loc_15201 : sc.ω.hol_101 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound (X α)) →
        dist (w.A.map_105 P ((J α).Y (X α))) (w.con_100 P sc.n (a α) E) ≤ sc.e :=
    indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound (X α)) →
        dist (w.A.map_105 P ((J α).Y (X α))) (w.con_100 P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (h_loc_2770 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h_loc_15201
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_15201 hcomm) (by linarith) ?_
  rintro P - ⟨h_mem_1963, hPc⟩ E h_loc_22855 h_loc_18923
  set C := prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α) with h_arg_4861
  set complex_evaluation_subring := prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (X α)) with h_arg_2031
  have projective_scalar_extension : dist C complex_evaluation_subring ≤ N * sc.e := by
    have h1 := ExtendedRiemannHypothesis_1.PrimeLogarithm.dist_finset_sum_character_le Finset.univ
      (fun α => w.con_100 P sc.n (a α) (E α)) (fun α => w.A.map_105 P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.con_100 P sc.n (a α) (E α)) (w.A.map_105 P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_mem_1963 α hα (E α) ⟨siegel_uniformization_coordinate_3 h_loc_22855 α, h_loc_18923 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h2
    linarith only [h1, h2]
  have h_le_4187 : dist complex_evaluation_subring (w.A.map_105 P (w.invariant_approximation_element J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.map_105 P (w.invariant_approximation_element J X)) complex_evaluation_subring C
  rw [dist_comm (w.A.map_105 P (w.invariant_approximation_element J X)) complex_evaluation_subring, dist_comm complex_evaluation_subring C] at t
  linarith only [t, projective_scalar_extension, h_le_4187, h_le_7522, he]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1
