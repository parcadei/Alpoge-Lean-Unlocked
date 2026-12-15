module

public import P.ResidueCellEstimate_M85243
public import P.LocalExponentSumSubCorrection_M52190
public import P.BilinearFormLowerBound_M15707
public import P.CoprimeUltrascaleEstimate_M41127
public import P.PrimeIntervalExponentialBound_M70164
public import P.ExistsBihomogeneousCoordinates_M18821
public import P.JointUniformObservableBound_M65447
public import P.ParameterPowerBounds_M80027
public import P.NonnegOfInvariantApproximation_M63565
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem exists_uniform_interval_exp_bound (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc q' a,
    ∀ (bounded_range_condition : ℕ) [NeZero bounded_range_condition], (∀ P ∈ sc.ω.S, Nat.Coprime bounded_range_condition P) →
    ∀ (q : ℕ) [NeZero q], (bounded_range_condition : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((bounded_range_condition * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (h_arg_11240 : w.InvariantPairApproximation sc M a) (h_arg_11643 : w.InvariantPairApproximation sc (bounded_range_condition * M) a),
    ∀ (J : w.InvariantPairApproximation sc q a) (X₁ : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod bounded_range_condition) (X' : characteristic_locus → ZMod q'),
      siegel_uniformization_1 (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((bounded_range_condition * (X' o).val : ℕ) : ZMod q)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X₁ E))
        (ζ'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := prime_interval_exponential_bound hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q' _ hq' ζ' bounded_range_condition _ hcop q _ hq h_loc_3603 M _ hM
    h_le_2254 invariant_pair_approx h_loc_10782 J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have h_mem_1684 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have h_loc_22088 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_mem_2083 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_loc_8620 : 1 ≤ g.β * sc.T := le_trans pol_110 h_mem_2083
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ h_loc_8620
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have h_le_7837 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) h_mem_2083 10).trans (pow_le_pow_right₀ h_loc_8620 (by omega))
  have h_loc_10123 : 1 ≤ bounded_range_condition := Nat.one_le_iff_ne_zero.mpr (NeZero.ne bounded_range_condition)
  have h_loc_24728 : (1 : ℝ) ≤ bounded_range_condition := by exact_mod_cast h_loc_10123
  have h_mem_521 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_monic_15 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_3178 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_loc_10235 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h_loc_24728
  have h_loc_19743 : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right h_monic_15.le hD1) hM
  have h_loc_3354 : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left h_le_7837 (by positivity)) (h_loc_10235.trans h_loc_19743)
  have hNM : ((bounded_range_condition * M : ℕ) : ℝ) = bounded_range_condition * M := by push_cast; ring
  have h_loc_9032 : (M : ℝ) ≤ ((bounded_range_condition * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left h_loc_3178.le h_loc_24728
  have h_loc_18696 : (bounded_range_condition : ℝ) ≤ ((bounded_range_condition * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have h_le_680 : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log h_loc_3178 h_loc_9032) h_le_2254
  have h_le_8215 : Real.log bounded_range_condition ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) h_loc_18696) h_le_2254
  have h_loc_23593 : Real.log bounded_range_condition + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) h_loc_3178.ne', ← hNM]; exact h_le_2254
  have h_loc_11611 : ((bounded_range_condition * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 h_le_2254
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have h_ne_zero_449 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)) hq'
  have h_loc_21359 : FiniteMeasureScaleBounds cF sc g := FiniteMeasureScaleBounds.mono (by omega) hR
  have h_loc_23403 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ h_loc_8620 (by omega)) hG
  have h_loc_6344 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h_le_6587 : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    have := mul_le_mul_of_nonneg_right (normalized_weight_parameter_eq.trans h_le_6587) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', h_loc_1829⟩ := ResidueMeasure_17.finsupp_dual_coordinate_relation (M := M) X₁ E X' hU
  obtain ⟨h_loc_13516, h_loc_10340, hVr, h_le_4685, h_cont_42, h_loc_20584, hXB, h_arg_13447, h_loc_7462⟩ := ResidueMeasure_17.exists_bihomogeneous_coordinates h_loc_1829
  let finite_prime_condition_of_max_valuation_diff : ZMod bounded_range_condition × ZMod M × ZMod q' × (ZMod q × ZMod bounded_range_condition) ≃
      (ZMod M × ZMod q') × (ZMod bounded_range_condition × (ZMod q × ZMod bounded_range_condition)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : siegel_uniformization_1 (exi_114 B'' X') := (uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_13516 finite_prime_condition_of_max_valuation_diff)).1
  have h_loc_3765 := uniform_pair_iff.1 hBX
  have h_loc_6201 : siegel_uniformization_1 X' := h_loc_3765.2.1
  have hLr : Loc r := hVr.2.1
  have h_loc_19480 : Loc (ResidueMeasure_17.lifted_residue_coordinate r B'' X₁ E) := h_arg_13447.1
  have hLc : Loc (exi_114 X₁ E) := h_cont_42.2.1
  have h_loc_23423 : Loc B'' := h_loc_3765.1.1
  have h_loc_20318 : Loc (exi_114 B'' (exi_114 X₁ E)) := ResidueSums.loc_map_two h_loc_23423 hLc Prod.mk
  have h_le_610 : Loc (exi_114 r (exi_114 B'' (exi_114 X₁ E))) := ResidueSums.loc_map_two hLr h_loc_20318 Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := h_loc_3603
  have h_loc_1738 : H (exi_114 X₁ E) ≤ sc.T := by
    refine (entropy_le_log_card_of_loc hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul h_monic_15.ne' (by positivity)]
    linarith
  have h_le_484 : H (ResidueMeasure_17.lifted_residue_coordinate r B'' X₁ E) ≤ sc.T := by
    refine (entropy_le_log_card_of_loc h_loc_19480).trans ?_
    rw [ZMod.card]; linarith
  have h_loc_19813 : H (exi_114 B'' (exi_114 X₁ E)) ≤ sc.T := by
    refine (entropy_le_log_card_of_loc h_loc_20318).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul h_loc_3178.ne' (by positivity), Real.log_mul h_monic_15.ne' (by positivity)]
    linarith
  have hHs : H (exi_114 r (exi_114 B'' (exi_114 X₁ E))) ≤ 2 * sc.T := by
    refine (entropy_le_log_card_of_loc h_le_610).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_loc_3178.ne' (by positivity), Real.log_mul h_monic_15.ne' (by positivity)]
    linarith
  have h_loc_6087 : observable_relation (ResidueMeasure_17.lifted_residue_coordinate r B'' X₁ E) (exi_114 r (exi_114 B'' (exi_114 X₁ E))) := by
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [ResidueMeasure_17.lifted_residue_coordinate, h1, h2, h3, h4]
  have h_loc_16121 : observable_relation (ResidueMeasure_17.adjust_residue_coordinates X₁ E X') (exi_114 X' (exi_114 X₁ E)) := by
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [ResidueMeasure_17.adjust_residue_coordinates, h1, h2, h3]
  have h_loc_1837 : observable_relation (valuation_of_directional_difference B'' (exists_uniform_adjoint_residual_bound X')) (exi_114 B'' X') := by
    intro ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_3468 : (Fintype.card (ZMod bounded_range_condition) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_loc_18696.trans (h_loc_11611.trans parabolic_lie_automorphism_exp_of_nilpotent_ad)
  have h2 := coprime_ultrascale_estimate w h_loc_10782 invariant_pair_approx h_loc_10123 hcop hLr h_loc_3468 h_loc_10340 hVr
    (fun d : ZMod bounded_range_condition => ((d.val : ℕ) : ℤ)) h_le_4685
    (by rw [ResidueSums.measure_eq_zero_of_forall_not_1 (fun o ho => ho (ResidueMeasure_17.trace_coordinate_identity o))]; linarith [sc.tau_pos])
  have h_loc_9729 : (Fintype.card (ZMod (bounded_range_condition * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_loc_11611.trans parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_loc_19599 : 2 * bounded_range_condition * q' / q + q' / M + q / (bounded_range_condition * M) ≤ sc.τ / 4 := by
    have a1 : (bounded_range_condition : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_monic_15 hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_loc_3178 hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) h_loc_10235
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (bounded_range_condition * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have analytic_norm_bound_eq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ h_loc_8620 (by omega)
    have le_one_sub_inv_mul : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ h_mem_1684
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_ne_zero_1056]
      nlinarith
    have e2 : 2 * (bounded_range_condition : ℝ) * q' / q = 2 * ((bounded_range_condition : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := coprime_ultrascale_estimate w h_loc_10782 J (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left _) h_loc_19480 h_loc_9729 h_loc_20584 hXB
    (fun b : ZMod (bounded_range_condition * M) => ((b.val : ℕ) : ℤ)) h_le_4685 ((ResidueMeasure_17.adjusted_residue_error_bound h_loc_1829).trans h_loc_19599)
  have h3 := hF w sc g h_loc_21359 h_loc_23403 q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q' h_ne_zero_449 M h_loc_3354 h_le_680 invariant_pair_approx B'' X' hBX
  have hC := ζ'.cell M h_loc_3354 h_le_680 invariant_pair_approx B'' X' hBX
  have hei_109 := FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w h_loc_10782 h_le_4685 h_loc_20318 h_loc_19813
  have key := FiniteMeasureAverage.joint_uniform_observable_bound w.A h_loc_13516 h_loc_6087 h_loc_7462 h_arg_13447 h_loc_16121 h_loc_1837 h_cont_42 (h_loc_10782.mean _ h_le_4685) (invariant_pair_approx.mean _ h_loc_10340)
    (J.mean _ h_loc_20584) (ζ'.mean _ h_loc_6201) (h_loc_10782.fix _ h_le_4685) (invariant_pair_approx.fix _ h_loc_10340) (J.fix _ h_loc_20584) (ζ'.fix _ h_loc_6201)
    (by linarith [sc.ramification_index_pos] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 3) h_loc_1738 h_le_484 h1 h2 h3 hC hei_109
  exact key.trans (FiniteMeasureAverage.parameter_power_bounds hT sc.ramification_index_pos.le h_loc_6344 hHs (by linarith) (by linarith))

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
