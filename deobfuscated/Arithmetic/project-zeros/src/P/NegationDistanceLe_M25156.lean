module
public import P.ResidueDerivationData_M23050
public import P.RationalUltrascale_M24752
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.IndependentPairApproximation_M17583
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ConeOfNonnegativeFamily_M90789
public import P.ModularEstimateOfDomination_M58996

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem negation_distance_le (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.InvariantPairApproximation sc Q a) {B : characteristic_locus → ZMod Q} (hB : siegel_uniformization_1 B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_952 : siegel_uniformization_1 fun o => -B o := siegel_uniformization_1.comp hB (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.neg (ZMod Q)))
  have hB0 : thi_100 (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y fun o => -B o)) (w.A.map_105 P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names (fun o => -B o) h_le_952
    have n₂ : sc.ω.hol_101 sc.e _ := J.names B hB
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have h_loc_17958 : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_368, hm]
      push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J.hat]
    have h_le_382 : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 h_ne_zero_368.le) h_loc_17958
    obtain ⟨E, h_loc_22855, h_arg_6789⟩ := exists_prime_power_coordinate_pair (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have h_loc_12499 : siegel_uniformization_1 fun o => c - E o := siegel_uniformization_1.comp h_loc_22855 (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.subLeft c))
    have h_loc_13119 : modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound B) := ⟨h_loc_22855, by linarith⟩
    have h_le_8799 : modular_event_bound sc.τ (fun o => c - E o) (exists_uniform_adjoint_residual_bound fun o => -B o) := by
      refine ⟨h_loc_12499, ?_⟩
      have hsum := ResidueSums.measure_le_add_of_cover (B := fun o => E o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ h_le_8799
    have d₂ := h₂ E h_loc_13119
    have hcone : w.con_100 P sc.n a (fun o => c - E o) = w.con_100 P sc.n a E := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      congr 1
      have hneg := com_125.Cone.sum_filtration_increments_neg (w.sys P h7) J.concatenate_intervals h_loc_12499
      have h_loc_6260 : siegel_uniformization_1 fun o => -(c - E o) := siegel_uniformization_1.comp h_loc_12499 (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.neg (ZMod m)))
      have orbit_height := com_125.Cone.filtration_increment_dist_le (w.sys P h7) J.concatenate_intervals (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_6260 h_loc_22855
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have h_ne_zero_173 : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (entropy_nonneg _)
        have h1 := entropy_le_of_observable (Ari_102.PrimeLocalAnalysis.ResidueSums.loc_const ()) (Z' := fun _ : characteristic_locus => -c) (fun _ _ _ => rfl)
        have h2 := entropy_le_log_card_of_loc (Ari_102.PrimeLocalAnalysis.ResidueSums.loc_const ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [h_ne_zero_173, Real.sqrt_zero, mul_zero] at orbit_height
      rw [← hneg]
      exact dist_le_zero.mp orbit_height
    calc dist (w.A.map_105 P (J.Y fun o => -B o)) (w.A.map_105 P (J.Y B))
        ≤ dist (w.A.map_105 P (J.Y fun o => -B o)) (w.con_100 P sc.n a fun o => c - E o) +
          dist (w.con_100 P sc.n a fun o => c - E o) (w.A.map_105 P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : characteristic_locus => () := Ari_102.PrimeLocalAnalysis.ResidueSums.loc_const ()
  have hH : H (fun _ : characteristic_locus => ()) ≤ sc.G := by
    have h1 := entropy_le_log_card_of_loc hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun _ : characteristic_locus => ()).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w hc hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_loc_5546 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y fun o => -B o) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun _ : characteristic_locus => ()))
        (w.A.map_105 P (J.Y B) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun _ : characteristic_locus => ())) ≤ 2 * sc.e := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_22551 le_rfl ?_
    intro P _ hd
    refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ h_le_952) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_5546
  rw [valuation_matrix_const, box_zero_eq_top, box_zero_eq_top] at key
  linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
