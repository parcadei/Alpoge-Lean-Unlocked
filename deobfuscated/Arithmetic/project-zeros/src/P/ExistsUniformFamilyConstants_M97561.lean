module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.ExistsUniformRootCertificateExponent_M95884
public import P.ProfileSelfLe_M68962
public import P.ExistsLogScale_M27829
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_uniform_profile_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, ResidueCellEstimate w sc (q α) (root_window_weight h η P α),
      SquareCornerBounds (Inv_100.wei_100 fun α => (ζ α).toInv_100) (Inv_100.wei_100 fun α => (ζ' α).toInv_100) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_arg_3977, C₀, hS⟩ := eventually_scale_step_bound hH
  refine ⟨h_arg_3977, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have theta_pow_le_scale_1 : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (ScaleStepHypotheses.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hT : (0 : ℝ) < sc.T := by linarith
  have theta_addition_condition_of_plane_curve : ∀ α, SquareCornerBounds (ζ α).toInv_100 (ζ' α).toInv_100 (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.log_growth_bound_1
      linarith
    obtain ⟨Q, h_ne_zero_368, hQq, h_loc_8283, h_loc_21966, h_loc_3196⟩ :=
      ExponentialMoments.exists_log_scale hΘ theta_pow_le_scale_1 hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q h_loc_8283 h_loc_3196
    exact prime_power_residue_family_condition.square_corner_bounds_of_residue_cell hQq h_loc_21966 J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.coeff_gap_sub_one
    have h_le_1350 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans theta_pow_le_scale_1
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left h_le_1350 hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (SquareCornerBounds.wei_100 theta_addition_condition_of_plane_curve X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem exists_uniform_ultrascale_family_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η P α)) (ζ : ∀ α, ResidueCellEstimate w sc (q α) (root_window_weight h η P α)),
      SquareCornerBounds (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (ζ α).toInv_100) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_arg_3977, C₀, C, hC, H⟩ := exists_uniform_profile_constants hH
  obtain ⟨h_arg_12463, H₁⟩ := ultrascale_modular_bounds 0
  refine ⟨max h_arg_3977 h_arg_12463, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (ScaleStepHypotheses.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have theta_pow_le_scale_1 : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have h_loc_2028 := (ExponentialMoments.auxiliary_scale_bounds hΘ theta_pow_le_scale_1).1
  have hcell : ∀ α, ∃ h_loc_4676 : ResidueCellEstimate w sc (q α) (root_window_weight h η P α), h_loc_4676.toInv_100 = (J α).toEquivariantApproximation.toInv_100 := by
    intro α
    obtain ⟨h_loc_4676, h₀, _⟩ := prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT ((hq α).trans h_loc_2028) (J α)
    exact ⟨h_loc_4676, h₀⟩
  choose h_loc_4676 h_loc_21639 using hcell
  have key := hc hx (ScaleStepHypotheses.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq h_loc_4676 ζ
  simpa only [h_loc_21639] using key

theorem exists_uniform_family_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε, specialized_height_data s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho h_le_8337 hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.exists_normal_closure_valuations.scale_pow_le_2)
  have hη := s.step.coeff_gap_sub_one
  have h_le_3447 : η ≤ 1 / 50 := s.step.error_le_inv_two_pow.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : characteristic_locus → Box q, siegel_uniformization_1 X
  · obtain ⟨X, hX⟩ := hU
    rw [siegel_value_eq_of_uniformization _ X hX]
    have hBc := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
    have h_mem_952 : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : isi_100 ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y X) ^ 2 = ∑ α, isi_100 ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← pairing_self_eq_norm_sq]
      simp only [← pairing_self_eq_norm_sq]
      exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
    have pol_110 : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have theta_addition_condition_of_plane_curve : ∀ α, isi_100 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).norm_sq_eq_step_sum _ (hBc.1 α))).2
      have e2 := matrix_family_prime_weight_condition.ResidueDistribution_4.profile_self_le (n := sc.n) hh hη h_le_3447 hm (hP α)
      linarith
    have hpi : isi_100 ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, isi_100 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : isi_100 ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have form_nonneg_of_mem := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.mab_100 X hX
    have h_loc_16003 : isi_100 (st.y.Y X) ≤ dist (st.y.Y X) ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y X) +
        isi_100 ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold specialized_height_data
    rw [dif_neg hU]
    exact hR

theorem exists_finite_family_exponent_1 (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m : ℕ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    ∀ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.exists_normal_closure_valuations.scale_pow_le_2)
  exact matrix_family_prime_weight_condition.ResidueDistribution_4.profile_self_le hh s.step.coeff_gap_sub_one (s.step.error_le_inv_two_pow.trans (by norm_num)) hm (hP α)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
