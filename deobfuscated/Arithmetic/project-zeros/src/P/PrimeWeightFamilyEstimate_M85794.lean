module
public import P.WeightedResiduePairSum_M94630
public import P.ResidueFamilyCompatibility_M57371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone PrimeDensityBounds

theorem prime_weight_family_estimate (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (ch : Finset σ) (q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (bounded_range_condition α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
      (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)), siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X'))
        (w.weighted_residue_pair_sum (ultrascale_ball_weight sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X')) ((ultrascale_ball_weight sc g).toNNReal • w.residue_coordinate_family ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' bounded_range_condition _ _ m Q A hQ h_loc_21966 hA h_le_7275 h_loc_21562 X₁ E X' hU j
  classical
  obtain ⟨hY, h_mem_1021, h_loc_14659⟩ := residue_family_compatibility hU
  set cc : ℝ≥0 := (ultrascale_ball_weight sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, characteristic_locus → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, characteristic_locus → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (bounded_range_condition k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, observable_relation (U k) (exi_114 (X₁ k) (exi_114 (E k) (X' k))) := fun k ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have h_loc_1717 : ∀ k, observable_relation (R k) (exi_114 (X₁ k) (exi_114 (E k) (X' k))) := fun k ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have h_loc_19448 : ∀ k, observable_relation (exi_114 (X₁ k) (E k)) (exi_114 (X₁ k) (exi_114 (E k) (X' k))) := fun k ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have h_loc_24473 : joint_observable_condition U := joint_observable_of_pointwise hY hUY
  have h_integrable_31 : joint_observable_condition R := joint_observable_of_pointwise hY h_loc_1717
  have h_integrable_60 : joint_observable_condition fun k => exi_114 (U k) (R k) := joint_observable_of_pointwise hY fun k => observable_relation_pair_1 (hUY k) (h_loc_1717 k)
  have hPi : joint_observable_condition fun k => exi_114 (X₁ k) (E k) := joint_observable_of_pointwise hY h_loc_19448
  have h_le_928 : ∀ k, Loc (exi_114 (X₁ k) (exi_114 (E k) (X' k))) := fun k => (h_mem_1021 k).1
  have hle_119 : ∀ k, Loc (U k) := fun k => (h_le_928 k).smooth_curve_pair_function (hUY k)
  have h_loc_10868 : ∀ k, Loc (R k) := fun k => (h_le_928 k).smooth_curve_pair_function (h_loc_1717 k)
  have hPl : ∀ k, Loc (exi_114 (X₁ k) (E k)) := fun k => (h_le_928 k).smooth_curve_pair_function (h_loc_19448 k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (bounded_range_condition k.1 / Q j) ∧
      Indep (U k) (R k) ∧ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) =
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (U k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := prime_incidence_weight_factorization hQ A hk
    rw [← h_le_7275 k.1 hch] at hs
    have hD : NeZero (bounded_range_condition k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (bounded_range_condition k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have h_mem_2487 : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.omega_dvd_modulus k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := coprime_residue_decomposition (h_loc_14659 k) (Q j) (bounded_range_condition k.1 / Q j) (Ω k.1) h_mem_2487 (hF.omega_dvd_modulus k.1) hs.1 hs.2
    have log_104 : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have projection_relations_vanish : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (bounded_range_condition k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [log_104, projection_relations_vanish]; exact hi, ?_⟩
    rw [log_104, projection_relations_vanish, ← (independent_sum_and_orthogonality hi).1]
    refine valuation_matrix_eq_of_same_fibers hf fun ω ω' h => ?_
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have h_loc_10601 : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have log_104 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [log_104]
      exact indep_const_of_loc _ (h_loc_10868 k)
  have h_loc_10636 : Indep (fun ω k => U k ω) (fun ω k => R k ω) := indep_pi_of_coordinatewise h_integrable_60 h_loc_24473 h_integrable_31 h_loc_10601
  have h_loc_19636 : ∀ k : σ × Fin N, k.1 ∈ ch → witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (U k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (R k) := by
    intro k hk
    by_cases h_loc_24641 : k.1 ∈ A j
    · exact (hsplit k h_loc_24641).2.2
    · have log_104 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_loc_24641]
      have projection_relations_vanish : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, h_loc_24641, hk]
      rw [log_104, valuation_matrix_const, zero_box_add_1, projection_relations_vanish]
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [exi_114, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [exi_114, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have h_loc_24000 : ∀ (k : σ × Fin N) {Γ : Type} (V : characteristic_locus → Γ), Loc V → observable_relation V (exi_114 (X₁ k) (exi_114 (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (exi_114 (X₁ k) (exi_114 (E k) (X' k))) (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) := fun k Γ V hV h_le_924 c =>
    ⟨by rw [Mri_100.residue_weight_eq_succ, (mem_polar_cone_of_local hV).mul_volume_ball_le_lintegral_of_circle_average, mul_zero],
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc hV).mono h_le_924)⟩
  have hcell : cc • w.residue_coordinate_family ch X₁ E = prime_power_fiber_scaling_finset_sum Finset.univ (fun k => cc • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (U k)) ⊞₂
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k => cc • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (R k)) := by
    obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hPi
      (x := fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k))) fun k => ⟨mem_polar_cone_of_local (hPl k), bounded_parameter_set_of_loc (hPl k)⟩
    unfold FlatUltrafilterModel.residue_coordinate_family
    rw [com_125.smul_finset_sum_character, sum_filter_eq_of_neutral h_loc_5357 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_loc_5357.smul _ _ (hmem k),
      (filtration_estimate_of_indep hY (fun k => h_loc_24000 k _ (hle_119 k) (hUY k) cc) fun k => h_loc_24000 k _ (h_loc_10868 k) (h_loc_1717 k) cc).1]
    refine finset_sum_character_congr_1 fun k _ => ?_
    split_ifs with hk
    · rw [h_loc_19636 k hk, smul_metric_cone_box]
    · have h_loc_24641 : k.1 ∉ A j := fun h => hk (hA j h)
      have log_104 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_loc_24641]
      have projection_relations_vanish : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_loc_24641, hk]
      rw [log_104, projection_relations_vanish, valuation_matrix_const, valuation_matrix_const, MetricCone.smul_zero_1, zero_box_add_1]
  have h_loc_3318 : w.weighted_residue_pair_sum (ultrascale_ball_weight sc g) Ω (Q j) (A j) X₁ E =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k => cc • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (U k)) := by
    obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_loc_24473
      (x := fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (U k)) fun k => ⟨mem_polar_cone_of_local (hle_119 k), bounded_parameter_set_of_loc (hle_119 k)⟩
    have log_104 : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold FlatUltrafilterModel.weighted_residue_pair_sum
    rw [sum_filter_eq_of_neutral h_loc_5357 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← log_104 k hk]; exact h_loc_5357.smul _ _ (hmem k)]
    refine finset_sum_character_congr_1 fun k _ => ?_
    split_ifs with hk
    · rw [← log_104 k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, valuation_matrix_const, MetricCone.smul_zero_1]
  rw [sum_smul_valuation_matrix _ h_loc_24473 hle_119, sum_smul_valuation_matrix _ h_integrable_31 h_loc_10868] at hcell
  rw [sum_smul_valuation_matrix _ h_loc_24473 hle_119] at h_loc_3318
  have h_loc_20584 : ∀ k, siegel_uniformization_1 (residue_family_transform ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := siegel_uniformization_1.siegel_uniformization_add_right_function (h_mem_1021 k) fun p : ZMod (bounded_range_condition k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((bounded_range_condition k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : residue_family_transform ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((bounded_range_condition k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [residue_family_transform, hk, add_assoc]
      rw [e]
      exact (uniform_pair_iff.1 h).1
    · have e : residue_family_transform ch X₁ E X' k = X₁ k := funext fun ω => by simp [residue_family_transform, hk]
      rw [e]
      exact (uniform_pair_iff.1 (h_mem_1021 k)).1
  have hXY : ∀ k, observable_relation (residue_family_transform ch X₁ E X' k) (exi_114 (X₁ k) (exi_114 (E k) (X' k))) := fun k ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [residue_family_transform, h.1, h.2.1, h.2.2]
  set y := w.invariant_pair_value N J (residue_family_transform ch X₁ E X') with hy
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [hy, FlatUltrafilterModel.invariant_pair_value, FlatUltrafilterModel.invariant_approximation_element]
    exact w.projection_sum_eq_zero_1 _ _ fun k _ => (J k.1).mean _ (h_loc_20584 k)
  have adj_101 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_mem_2083 : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.log_terms_le_fractional_powers.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.one_le_z, hM.valuation_bound_of_transcendental_ratio]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.pow_le_scale_1
  have h_loc_8089 : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.valuation_bound_of_transcendental_ratio, hM.one_le_z, hM.pow_le_scale_1]
  have h_mem_2352 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have h_inj_100 : observable_relation (R k) (exi_114 (X₁ k) (E k)) := fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have h_loc_10425 : (bounded_range_condition k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ h_mem_2083
      have h3 := h_loc_21562 k.1 hk
      have h0 : (0 : ℝ) ≤ bounded_range_condition k.1 := Nat.cast_nonneg _
      calc (bounded_range_condition k.1 : ℝ) = bounded_range_condition k.1 * 1 * 1 := by ring
        _ ≤ bounded_range_condition k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have tan_101 : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have form_nonneg_of_mem : (0 : ℝ) < bounded_range_condition k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (exi_114 (X₁ k) (E k)) := entropy_le_of_observable (hPl k) h_inj_100
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (bounded_range_condition k.1))) := entropy_le_log_card_of_loc (hPl k)
      _ = Real.log (q k.1) + Real.log (bounded_range_condition k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul tan_101.ne' form_nonneg_of_mem.ne']
      _ ≤ z + z := add_le_add (hF.measure_eq_1 k.1) ((Real.log_le_log form_nonneg_of_mem h_loc_10425).trans (hF.measure_eq_1 k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => R k ω) := by
    have e1 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω k => R k ω) =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun k => (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (R k)) := by
      rw [sum_smul_valuation_matrix _ h_integrable_31 h_loc_10868, one_smul]
    have blo_104 : ∀ k : σ × Fin N, ((J k.1).Y (residue_family_transform ch X₁ E X' k)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (exi_114 (X₁ k) (exi_114 (E k) (X' k))) ((J k.1).Y (residue_family_transform ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (h_loc_20584 k), ((J k.1).fix _ (h_loc_20584 k)).mono (hXY k)⟩
    rw [hy, e1, FlatUltrafilterModel.invariant_pair_value, FlatUltrafilterModel.invariant_approximation_element, (filtration_estimate_of_indep hY blo_104 fun k => h_loc_24000 k _ (h_loc_10868 k) (h_loc_1717 k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w (J k.1) (h_loc_20584 k) (h_loc_10868 k) (h_mem_2352 k hk)
    · have h_loc_24641 : k.1 ∉ A j := fun h => hk (hA j h)
      have projection_relations_vanish : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_loc_24641, hk]
      rw [projection_relations_vanish, valuation_matrix_const, bilinear_form_zero_right]
      have := sc.ramification_index_pos
      nlinarith
  have exc_101 : 0 ≤ ultrascale_ball_weight sc g := by
    unfold ultrascale_ball_weight
    have := g.beta_condition
    positivity
  have ht : ultrascale_ball_weight sc g ≤ 2 * z * g.β := by
    unfold ultrascale_ball_weight
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.scale_error_le_fourth_pow g.beta_condition.le
    have h2 := hM.exp_le_pow_mul_exp
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.beta_condition; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.one_le_z, g.beta_condition])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have hme_102 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.log_terms_le_fractional_powers.1.1 hme_102.le
      rwa [inv_mul_cancel₀ hme_102.ne'] at this
    have := sc.ramification_index_pos
    nlinarith
  have hnum := scaled_product_le_div_sq adj_101 (hM.one_le_z.trans hM.valuation_bound_of_transcendental_ratio) hM.valuation_bound_of_transcendental_ratio hST sc.ramification_index_pos.le he g.beta_condition.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have h_loc_8499 : Loc fun ω k => U k ω := local_of_coordinatewise_local hle_119
  have h_loc_23767 : bou_100 (fun ω k => U k ω) (cc • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => U k ω) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc h_loc_8499)
  have hx0 : (cc • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => U k ω).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.residue_weight_eq_succ, (mem_polar_cone_of_local h_loc_8499).mul_volume_ball_le_lintegral_of_circle_average, mul_zero]
  have key := zero_projection_scaling hI (Q j) h_loc_10636.symm h_loc_23767 hx0 hy0 cc
  have h_loc_20428 : (cc : ℝ) = ultrascale_ball_weight sc g := Real.coe_toNNReal _ exc_101
  have hei_109 : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * matrix_family_bilinear_form y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω k => R k ω) := by
    rw [h_loc_20428]
    have := mul_le_mul_of_nonneg_left hip exc_101
    nlinarith
  unfold FlatUltrafilterModel.prime_pairing
  rw [h_loc_3318, hcell]
  linarith

end ExtendedRiemannHypothesis_1
