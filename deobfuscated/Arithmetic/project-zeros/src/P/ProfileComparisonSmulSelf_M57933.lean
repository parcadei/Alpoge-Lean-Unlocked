module
public import P.SignOrderZero_M85494
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem profile_comparison_smul_self (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    profile_comparison n (c • a) (c • a) = (c : ℝ) ^ 2 * profile_comparison n a a := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem fifth_error_lt_one (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : prime_power_residue_family_condition.neg_mul_error_bound sc 5 < 1 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have hlo_156 : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le hlo_156 aev_102.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem marked_fiber_approximation_bound (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (exh_100 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : siegel_uniformization_1 X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * profile_comparison sc.n (g α) (g α)) -
        prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤
      isi_100 ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ => Q') v ρ₀ (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have h_loc_20222 := complex_period_condition.invariant_approximation_of_modular_divisibility (Q := fun _ => Q) (Q' := fun _ => Q') aev_102 v wed_100 ρ₀ hρ J
    (fun α => (J α).concatenate_intervals) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => exh_100) hnm
  obtain ⟨P, h_loc_14536, hP⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (h_loc_20222 X hX) (fifth_error_lt_one aev_102)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tau_eq_1
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.linear_count_le_log_cube, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) h_loc_19448 _
  have h_loc_24509 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have h_loc_6395 : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) h_loc_19448
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h_mem_1963 (by linarith : (0 : ℝ) ≤ sc.T)]
  have parabolic_lie_automorphism_iff_real : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have h_mem_2499 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, h_loc_22855, h_arg_6789⟩ := uniform_coordinates_at_good_prime (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => parabolic_lie_automorphism_iff_real)
  have h_exists_120 : ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (h_arg_6789 α).trans ?_
    rw [div_le_div_iff₀ h_loc_24509 (by linarith)]
    exact_mod_cast h_loc_6395
  have hd := hP (fun o α => E α o) h_loc_22855 h_exists_120
  have hnt := prime_power_sign_order_estimate (w := w) P h7 sc.n (complex_period_condition.sign_order_of_weights ρ₀ g) (fun φ i => ?_) (fun o α => E α o) h_loc_22855 v
  rotate_left
  · exact com_125.PrimeDistribution_7.family_bound_smul (J (φ, i)).concatenate_intervals _
  rw [← Ari_102.DenseRationalPlaceSystem.integrality_test_map_residue P]
  have h_loc_3952 : ∑ φ, sign_order_distance (P : ℕ) sc.n (complex_period_condition.sign_order_of_weights ρ₀ g φ) (complex_period_condition.sign_order_of_weights ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * profile_comparison sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold sign_order_distance complex_period_condition.sign_order_of_weights
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo hs hs, profile_comparison_smul_self]
  rw [h_loc_3952] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * profile_comparison sc.n (g α) (g α)) =
      isi_100 ((w.core P).exi_102 (complex_period_condition.marked_fiber_observable (w := w) P sc.n (complex_period_condition.sign_order_of_weights ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (matrix_norm_nonneg _)]
  rw [hsq]
  have h_loc_16003 := dist_triangle ((w.core P).exi_102 (complex_period_condition.marked_fiber_observable (w := w) P sc.n (complex_period_condition.sign_order_of_weights ρ₀ g) (fun o α => E α o) v))
    (w.A.map_105 P ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ => Q') v ρ₀ (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold isi_100
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11
