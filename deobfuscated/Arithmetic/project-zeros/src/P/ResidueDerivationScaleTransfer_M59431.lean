module

public import P.ConcatenateIntervalsLeOne_M49501
public import P.ResidueDerivationData_M92805
public import P.IntegerScaleCutoff_M33881

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics

open com_125

theorem residue_derivation_scale_transfer : ∃ relation_idempotent_presentation : ℕ, ∀ differential_coefficient_eval c : ℕ, (differential_coefficient_eval + 1) * relation_idempotent_presentation ≤ c → 20 * (differential_coefficient_eval + 2) ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) {B x : ℝ} {sc sc' : RationalUltrascale} {h : ℝ}, ResidueDerivationData c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (differential_coefficient_eval + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((integer_scale_cutoff β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, integer_count_condition β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.InvariantPairApproximation sc' q (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := ExtendedRiemannHypothesis_1.uniform_prime_scale_estimate
  refine ⟨relation_idempotent_presentation, ?_⟩
  intro differential_coefficient_eval c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f h_ne_zero_1056 _ hlt_103 h_le_3447 hK hW hnn
    q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_3732 : (1 : ℝ) ≤ h := hme_102.trans hs.scale_pow_le_2
  have h_loc_7048 : relation_idempotent_presentation ≤ c := le_trans (Nat.le_mul_of_pos_left relation_idempotent_presentation (Nat.succ_pos differential_coefficient_eval)) hc1
  have hTT' : sc.T ≤ sc.T ^ (differential_coefficient_eval + 1) := le_self_pow₀ pol_110 (Nat.succ_ne_zero differential_coefficient_eval)
  have h_le_8719 : (sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ pol_110 hc1
  have h_lt_82 : 0 < (sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation := pow_pos (pow_pos adj_101 _) _
  have h_mem_2083 : (h * sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ h_le_3732 h_loc_7048) h_le_8719 h_lt_82.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation)⁻¹ := inv_anti₀ h_lt_82 h_le_8719
  have h_lt_1305 : 0 ≤ integer_scale_cutoff β₀ η := by
    unfold integer_scale_cutoff
    exact Int.ceil_nonneg (div_pos h_ne_zero_1056 hlt_103).le
  have h_loc_5 : (((integer_scale_cutoff β₀ η).toNat : ℕ) : ℝ) = ((integer_scale_cutoff β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h_lt_1305]
  have h_loc_12435 : (((integer_scale_cutoff β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [h_loc_5]
    have h1 : ((integer_scale_cutoff β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold integer_scale_cutoff
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ hlt_103.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 hlt_103
    linarith
  let g : FiniteSetWithZeroAndFinset := ⟨h, η, (integer_scale_cutoff β₀ η).toNat, by linarith, hlt_103, h_le_3447⟩
  have h_loc_16275 : AdmissibleScale relation_idempotent_presentation sc' g (sc.T ^ (differential_coefficient_eval + 1)) := by
    unfold AdmissibleScale
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((integer_scale_cutoff β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [h_loc_5]
      exact hK.trans hTT'
    · show Real.exp ((((integer_scale_cutoff β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 h_loc_12435
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
        _ ≤ _ := hTT'
    · exact h_le_8719.trans hs.scale_pow_le_2
    · rw [hlo]
      exact h_mem_2083.trans hs.lower_scale_ge
    · rw [hω]
      exact h_mem_2083.trans hs.bound_trans_eq
    · rw [hlo]
      exact hs.valuation_identity
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.scale_bounds_1
  have hτ' : sc'.τ ≤ ((sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation)⁻¹ := by
    rw [hτ]
    have he0 := sc.ramification_index_pos
    have has_matrix_derivative_at_ratio : 0 ≤ sc.e / sc.T := div_nonneg he0.le adj_101.le
    have exists_normalized_moment_derivative : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hme_102
    have he1 := hs.linear_count_le_log_cube
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one has_matrix_derivative_at_ratio (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have h_loc_852 : ∀ α : Fin N × Fin n × Fin M,
      (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1).AffineRelationSystem sc'.n 0 (integer_scale_cutoff β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
    · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact eva_108 (by simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hlt_103).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((integer_scale_cutoff β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold integer_scale_cutoff
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ integer_scale_cutoff β₀ η := by exact_mod_cast h3
      omega
  have hk : integer_scale_cutoff β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have h_ne_zero_835 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation ≤ q := by
    rw [hY, hn]
    exact tangent_size_one_of_height_axioms
  have h_loc_20234 : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact rat_norm_inv_two_le_one
  exact blo_104 w sc' g (sc.T ^ (differential_coefficient_eval + 1)) (by rw [hT]; exact hTT') (by rw [he]) h_loc_16275
    (by rw [hG]; exact h_mem_2083.trans hs.bound_eq_trans) hτ' (by rw [hτ]; exact hs.prime_estimate_identity)
    (fun α : Fin N × Fin n × Fin M => RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) (integer_scale_cutoff β₀ η) h_loc_852 hk
    q h_ne_zero_835 h_loc_20234

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.LogarithmicAsymptotics
