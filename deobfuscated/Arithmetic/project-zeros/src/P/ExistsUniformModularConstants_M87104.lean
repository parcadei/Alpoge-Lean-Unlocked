module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.WeightedProductBound_M65956
public import P.WeightConcatenateIntervals_M49644
public import P.RootWeightBounds_M47732
public import P.ExistsResidueComparisonWitness_M12658
public import P.ExistsUniformScaleStepConstants_M05506
public import P.TranslateCoordinatesBijective_M57399
public import P.DistEqCoordinateDist_M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_uniform_modular_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → RootEnumerationCertificate} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_arg_11094 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    RootBoxApproximation w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : Inv_100 w (Box fun _ : σ × Fin N => 2 ^ ex),
      cartier_image_condition v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, RootEnumerationCertificate.wt (scale_root_certificates_1 θ K α) η m 0 (matrix_sequence_bound_1.integer_scale η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      dist_le_of_observable_family_close v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, ResidueCellEstimate w sc (2 ^ e₃) (root_window_weight h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, prime_power_residue_family_condition.ResidueMomentBounds (ζ p)) →
        Le combine_residue_families_1 v (Inv_100.wei_100 fun p => (ζ p).toInv_100) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := invariant_projector_estimate hH
  obtain ⟨h_arg_6660, h_arg_10164, hmid⟩ := exists_scale_step_parameters cr
  obtain ⟨h_arg_4546, hfr⟩ := finite_root_family_estimate cr
  obtain ⟨h_arg_10854, h_arg_9521, h_loc_15676⟩ := scale_step_root_estimate hH cr
  obtain ⟨h_arg_8369, h_arg_9586, hcop⟩ := ResidueConfigurations.exists_modular_root_constants hH
  obtain ⟨h_arg_6316, h_arg_11688, C, integral_finset, hnum⟩ := FiniteResidueFamilies.exists_uniform_scale_step_constants cr
  obtain ⟨h_arg_9433, h_arg_11831, hsup⟩ := eventually_scale_step_bound hH
  obtain ⟨h_arg_13801, hfac⟩ := ultrascale_modular_bounds 0
  refine ⟨max (max (max h_arg_6660 h_arg_4546) (max h_arg_10854 h_arg_8369)) (max (max h_arg_6316 h_arg_9433) h_arg_13801),
    max (max (max h_arg_10164 cr) (max h_arg_9521 h_arg_9586)) (max h_arg_11688 h_arg_11831), C, integral_finset, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_le_100, h_le_4144⟩, h_le_4867, h_arg_14107⟩, ⟨h_arg_793, h_arg_6032⟩, h_arg_669⟩ := hce
  obtain ⟨scaled_observable_family, hM⟩ := hmid ce h_le_100
  obtain ⟨cF, hF⟩ := hfr ce h_le_4144
  obtain ⟨coordinate_transform, hB⟩ := h_loc_15676 ce h_le_4867
  obtain ⟨tot_100, h_loc_5678⟩ := hcop ce h_arg_14107
  obtain ⟨cN, hN⟩ := hnum ce h_arg_793
  obtain ⟨cS, hS⟩ := hsup ce h_arg_6032
  obtain ⟨eq_zero_of_forall_lie_eq_zero, h_finite_34⟩ := hfac ce h_arg_669
  refine ⟨max (max (max scaled_observable_family cF) (max coordinate_transform tot_100)) (max (max cN cS) eq_zero_of_forall_lie_eq_zero), ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0 h_loc_10102
    h_le_1001 h_le_8337 hm he prime_bound_le hδ1 h_le_1655 h_le_3342 hε0 congruent_one_pow hK hP h_le_3902 h_arg_2442 h_loc_21431 h_le_3553 hex hlo hN1 hN2 subgroup_image_eq_orbit
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hst.exists_normal_closure_valuations.scale_pow_le_2
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.inv_sq_pos
  have complex_coordinates : η ≤ 1 / 50 := hst.step.error_le_inv_two_pow.trans (by norm_num)
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := scaled_observable_family) (C₀' := h_arg_10164) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have bilinear_mem_shifted_stage := hst.mono (c' := coordinate_transform) (C₀' := h_arg_9521) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have period_series_value := hst.mono (c' := tot_100) (C₀' := h_arg_9586) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have finite_sequence_average := hst.mono (c' := cN) (C₀' := h_arg_11688) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have complex_transform := hst.mono (c' := cS) (C₀' := h_arg_11831) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have h_loc_15320 := hst.mono (c' := eq_zero_of_forall_lie_eq_zero) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, h_loc_2028, -⟩ := h_finite_34 hx h_loc_15320
  set WeightedColumnData : σ ⊕ σ → RootEnumerationCertificate := Sum.elim P (scale_root_certificates_1 θ K) with h_arg_5280
  have hle_123 : ∀ α, (WeightedColumnData α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η) := by
    rintro (i | i)
    · exact hP i
    · exact affine_relation_scale_family θ hK i
  set W : σ → ℝ := fun i => RootEnumerationCertificate.wt (scale_root_certificates_1 θ K i) η m 0 (matrix_sequence_bound_1.integer_scale η) with h_arg_5154
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := root_weight_bounds (P := scale_root_certificates_1 θ K i) (m := m) hη (hst.step.error_le_inv_two_pow.trans (by norm_num))
      (affine_relation_scale_family θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_arg_13837, h_arg_11167, h_arg_5908, h_arg_12243, h_arg_14402, h_arg_14607, h_arg_4137, h_arg_562, h_arg_7957, h_arg_9536, h_arg_1001, h_arg_9842, h_arg_9641, h_arg_10418, h_arg_10302, h_arg_5554, h_arg_3661, h_arg_11901,
    h_arg_10027, h_arg_5262, h_arg_1717⟩ := hN (W := W) hx finite_sequence_average hD0 h_loc_10102 h_le_1001 h_le_8337 hε0 congruent_one_pow h_le_3902 h_arg_2442 hex hlo he hN1 hN2 hW
  obtain ⟨s, h_arg_12582, h_ne_zero_1097, height_linear_forms_le⟩ := FiniteResidueFamilies.exists_finite_residue_comparison subgroup_image_eq_orbit N
  have h_le_881 : h_arg_11094 ≤ Θ := hst.theta_lower_bound
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_20743 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this exc_100.le
  have h_loc_5194 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have h_loc_3603 : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [h_loc_5194]; linarith
    · simp only [Sum.elim_inr]; rw [h_loc_5194]
  have h_loc_4942 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans hN1
  obtain ⟨log_height_rat_cast_le_1, h_loc_19040, h_arg_9811⟩ := h_loc_5678 N hx period_series_value hm hle_123 (fun α => (h_loc_3603 α).trans (he.trans h_le_881)) hlo_118 h_loc_5105 hD0
    h_loc_10102 h_le_1001 h_le_8337 hε0 (by linarith) h_loc_4942 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx complex_transform hm le_rfl
  have h_cont_47 : ∀ α, Nonempty (w.InvariantPairApproximation sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((WeightedColumnData α).concatenate_intervals h η)) := by
    intro α
    refine (hsupp (WeightedColumnData α) (hle_123 α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [h_loc_5194]; exact hlo
      · simp only [Sum.elim_inr]; rw [h_loc_5194]; linarith
    · linarith [h_loc_3603 α]
  let J : ∀ α, w.InvariantPairApproximation sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (root_window_weight h η WeightedColumnData α) :=
    fun α => (h_cont_47 α).some
  have hcell : ∀ i : σ, ∃ ζ : ResidueCellEstimate w sc (2 ^ (5 * sc.n)) ((scale_root_certificates_1 θ K i).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro i
    refine (hsupp _ (affine_relation_scale_family θ hK i)).2 _ ?_ ?_
    · rw [h_loc_5194]; push_cast; exact le_rfl
    · rw [h_loc_5194]; push_cast; exact h_arg_11167
  set G := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η) with hG
  have hβ : G.β = h := by simp [hG, ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
  have h_loc_4049 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη complex_coordinates hx sM h_arg_5908 he h_arg_12243
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, h_loc_20743⟩
    · exact ⟨hlo.trans h_loc_20743, le_rfl⟩
  have h_loc_14575 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, h_le_5518⟩ := hF (σ := σ ⊕ σ) (P := WeightedColumnData) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη complex_coordinates hx sF hm hle_123 h_loc_14575 hE h_arg_14402 h_arg_14607
  have h_loc_22238 : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [h_loc_22238] at h_le_5518
  obtain ⟨hB1, submodule_independence, finite_module_eq⟩ := hB (w := w) (σ := σ ⊕ σ) (P := WeightedColumnData) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx bilinear_mem_shifted_stage hm hle_123 he hE
  have hI : masked_coefficient_condition_1 w.A := fun ℓ _ _ hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  have hsum : ∑ i : σ, ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η WeightedColumnData (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η WeightedColumnData (Sum.inr i)) = h * W i := weight_concatenate_intervals hh hη hm (affine_relation_scale_family θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [h_loc_5194 e]
  obtain ⟨bounded_range_condition, _, y', -, -, h_loc_14826, h_loc_19431, h_le_453, h_le_1961⟩ := hdr w hI sc G Θ (e * Real.log 2) h_loc_4049 σ σ N
    (root_window_weight h η WeightedColumnData) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω h_le_5518 J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact submodule_independence (Sum.inl i)
        · exact submodule_independence (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact finite_module_eq (Sum.inl i) Q h1 h2
        · exact finite_module_eq (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => h_arg_4137) (fun _ => by rw [hβ]; exact h_arg_562)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.norm_sq_eq_step_sum X hX)
    (ResidueConfigurations.invariant_siegel_power N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_rat_cast_le_1 X hX, h_loc_19040 J X hX⟩) h_arg_7957 h_arg_9536 (by positivity) (by rw [hβ]; exact h_arg_1001)
    (by positivity) h_arg_9842 (by positivity) h_arg_9641 (h * sc.T ^ 2) sc.T sc.T⁻¹ h_loc_2028 h_arg_10302 (by rw [hβ]; exact h_arg_10418)
    (by
      show N * D + h - N * ∑ i : σ, ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η WeightedColumnData (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact h_arg_5554)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine cartier_image_condition_mono h_loc_14826 h_arg_10027 ?_ h_arg_1717
    show N * D + h - N * ∑ i : σ, ExtendedRiemannHypothesis_1.family_mass sc.n (root_window_weight h η WeightedColumnData (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact h_arg_5262
  · have h1 := h_loc_19431 _ _ _ (h_arg_9811 _ _ _ h_arg_12582) h_arg_3661
    refine analytic_matrix_bounds_mono h1 h_arg_11901 ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ h_le_6758 h_loc_9413
    have h1 := h_le_453 _ _ (h_ne_zero_1097 Q hQ h_le_6758 h_loc_9413)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := h_le_1961 _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (height_linear_forms_le ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (combine_residue_families_1 (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        translate_residue_coordinates (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [translate_residue_coordinates, combine_residue_families_1]
    rw [hact]
    exact h1

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
