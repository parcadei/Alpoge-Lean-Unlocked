module

public import P.WeightConcatenateIntervals_M49644
public import P.ExistsUniformFamilyConstants_M97561
public import P.SiegelUniformizationResidueBox_M78387
public import P.RootWeightBounds_M47732
public import P.PrimeParameterGrowthBound_M34466
public import P.ValCastSymm_M52606
public import P.PowLePowOfLogLe_M75739
public import P.DistEqCoordinateDist_M25890
public import P.ResidueConditionMono_M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_uniform_prime_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ h_arg_11094 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    RationalBoxApproximation w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (RationalBoxApproximation w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, RootEnumerationCertificate.wt (P α) η m 0 (matrix_sequence_bound_1.integer_scale η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, computability_principle_3⟩ := exists_uniform_residue_constant hH
  obtain ⟨h_arg_6660, h_arg_10164, hmid⟩ := exists_scale_step_parameters cr
  obtain ⟨h_arg_4546, hfr⟩ := finite_root_family_estimate cr
  obtain ⟨h_arg_10854, h_arg_9521, h_loc_15676⟩ := scale_step_root_estimate hH cr
  obtain ⟨h_arg_8369, h_arg_9586, hcop⟩ := ResidueConfigurations.exists_modular_root_constants hH
  obtain ⟨h_arg_6316, h_arg_11688, C, integral_finset, hnum⟩ := ResidueCardinality.exists_weighted_scale_bound cr
  obtain ⟨h_arg_9433, h_arg_11831, hsup⟩ := eventually_scale_step_bound hH
  refine ⟨max (max (max h_arg_6660 h_arg_4546) (max h_arg_10854 h_arg_8369)) (max h_arg_6316 h_arg_9433),
    max (max (max h_arg_10164 cr) (max h_arg_9521 h_arg_9586)) (max h_arg_11688 h_arg_11831), C, integral_finset, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_le_100, h_le_4144⟩, h_le_4867, h_arg_14107⟩, h_arg_793, h_arg_6032⟩ := hce
  obtain ⟨scaled_observable_family, hM⟩ := hmid ce h_le_100
  obtain ⟨cF, hF⟩ := hfr ce h_le_4144
  obtain ⟨coordinate_transform, hB⟩ := h_loc_15676 ce h_le_4867
  obtain ⟨tot_100, h_loc_5678⟩ := hcop ce h_arg_14107
  obtain ⟨cN, hN⟩ := hnum ce h_arg_793
  obtain ⟨cS, hS⟩ := hsup ce h_arg_6032
  refine ⟨max (max (max scaled_observable_family cF) (max coordinate_transform tot_100)) (max cN cS), ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst hlo_118 h_loc_5105 hD0 h_loc_10102 h_le_1001 h_le_8337 hm he hlo hε0 congruent_one_pow hP
    h_loc_2073 hf2 hN1 hN2 s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hst.exists_normal_closure_valuations.scale_pow_le_2
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.inv_sq_pos
  have complex_coordinates : η ≤ 1 / 50 := hst.step.error_le_inv_two_pow.trans (by norm_num)
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have h_le_881 : h_arg_11094 ≤ Θ := hst.theta_lower_bound
  have sM := hst.mono (c' := scaled_observable_family) (C₀' := h_arg_10164) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have bilinear_mem_shifted_stage := hst.mono (c' := coordinate_transform) (C₀' := h_arg_9521) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have period_series_value := hst.mono (c' := tot_100) (C₀' := h_arg_9586) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have finite_sequence_average := hst.mono (c' := cN) (C₀' := h_arg_11688) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have complex_transform := hst.mono (c' := cS) (C₀' := h_arg_11831) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => RootEnumerationCertificate.wt (P α) η m 0 (matrix_sequence_bound_1.integer_scale η) with h_arg_5154
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := root_weight_bounds (P := P α) (m := m) hη (hst.step.error_le_inv_two_pow.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_arg_13837, h_arg_11167, h_arg_5908, h_arg_12243, h_arg_14402, h_arg_14607, h_arg_4137, h_arg_562, h_arg_7957, h_arg_9536, h_arg_1001, h_arg_9842, h_arg_9641, h_arg_10027, h_arg_5262, h_arg_1717, h_arg_3751⟩ :=
    hN (W := W) hx finite_sequence_average hD0 h_loc_10102 h_le_1001 h_le_8337 hε0 congruent_one_pow hlo he h_loc_2073 hf2 hN1 hN2 hW
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_5194 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this exc_100.le
  have h_loc_4942 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans hN1
  obtain ⟨log_height_rat_cast_le_1, h_loc_19040, -⟩ := h_loc_5678 N hx period_series_value hm hP (fun _ => by rw [h_loc_5194]; linarith) hlo_118 h_loc_5105 hD0 h_loc_10102 h_le_1001 h_le_8337
    hε0 (by linarith) h_loc_4942 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx complex_transform hm le_rfl
  have h_cont_47 : ∀ α, Nonempty (w.InvariantPairApproximation sc (2 ^ e) ((P α).concatenate_intervals h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [h_loc_5194]; exact hlo
    · rw [h_loc_5194]; linarith
  let J : ∀ α, w.InvariantPairApproximation sc ((fun _ : σ => 2 ^ e) α) (root_window_weight h η P α) := fun α => (h_cont_47 α).some
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (2 ^ f α) ((P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [h_loc_5194]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast h_loc_2073 α
      push_cast
      exact mul_le_mul_of_nonneg_right this exc_100.le
    · rw [h_loc_5194]; linarith [hfe α]
  set G := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η) with hG
  have hβ : G.β = h := by simp [hG, ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
  have h_loc_4049 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη complex_coordinates hx sM h_arg_5908 he h_arg_12243
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, h_le_5518⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη complex_coordinates hx sF hm
    hP hst.step.names hE h_arg_14402 h_arg_14607
  obtain ⟨hB1, submodule_independence, finite_module_eq⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx bilinear_mem_shifted_stage hm hP
    he hE
  have hI : masked_coefficient_condition_1 w.A := fun ℓ _ _ hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  obtain ⟨bounded_range_condition, _, -, -, -, int_109⟩ := computability_principle_3 w hI sc G Θ (e * Real.log 2) h_loc_4049 σ N (root_window_weight h η P) (fun _ : σ => 2 ^ e) Ω h_le_5518
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => submodule_independence α)
    (fun α Q _ h1 h2 => finite_module_eq α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => h_arg_4137 α)
    (fun α _ => by rw [hβ]; exact h_arg_562 α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.norm_sq_eq_step_sum X hX)
    (ResidueConfigurations.invariant_siegel_power N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_rat_cast_le_1 X hX, h_loc_19040 J X hX⟩) h_arg_7957 h_arg_9536 (by positivity) (by rw [hβ]; exact h_arg_1001)
    (by positivity) h_arg_9842 (by positivity) h_arg_9641
  obtain ⟨st⟩ := ResidueCardinality.residue_window_estimate (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ int_109
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right h_arg_3751 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η P α) = h * W α := weight_concatenate_intervals hh hη hm (hP α)
    rw [h1, hβ, h_loc_5194 e]
  obtain ⟨st', -⟩ := RationalBoxApproximation.mono (D' := N * (D - h * (∑ α, RootEnumerationCertificate.wt (P α) η m 0 (matrix_sequence_bound_1.integer_scale η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact h_arg_5262)
    h_arg_10027 h_arg_1717 le_rfl st
  exact ⟨st'⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
