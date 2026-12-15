module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsCompatibleParameterFibers_M89922
public import P.IntervalIndexUnique_M29538
public import P.SmoothHomogeneousPresentation_M40442
public import P.RankOneMeasureComparison_M91997
public import P.PrimeIntervalExponentialBound_M70164
public import P.SiegelProjectionBound_M30320
public import P.CoprimeUltrascaleEstimate_M41127
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M50030
public import P.BinEntropyLeThreeSqrt_M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_modulus_approximation_constants_1 (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 B' X) →
      dist ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
        ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
        prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  classical
  obtain ⟨relation_idempotent_presentation, h_loc_17748⟩ := ExtendedRiemannHypothesis_1.LogarithmicWeights_1.NonnegativeMeasureBounds.rank_one_measure_comparison hH 100
  obtain ⟨cF, h_loc_16239⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hH 100
  refine ⟨10, relation_idempotent_presentation + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_2990 J B' X hU
  have hε := hS.ε_pos
  obtain ⟨q₀, h_arg_3603, h_arg_13321, h_arg_13453⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.epsilon_le_one_div_hundred]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have h_loc_16149 : ∀ α : NormalizedWeightCoordinates κ m, ExtendedRiemannHypothesis_1.LogarithmicWeights_1.SmoothHomogeneousPresentation relation_idempotent_presentation sc g q₀ (i₀ - kl) (kl + linear_approximation_filter) m (normalized_ball_weight g i₀ kl linear_approximation_filter α) N :=
    fun α => ExtendedRiemannHypothesis_1.PrimeResidueMeasure.exists_approximation_scale hE hS (by norm_num) (by omega) h_arg_3603 h_arg_13321 h_arg_13453 α
  have h_loc_9051 : ∀ α : NormalizedWeightCoordinates κ m, ExtendedRiemannHypothesis_1.LogarithmicWeights_1.SmoothHomogeneousPresentation cF sc g q₀ (i₀ - kl) (kl + linear_approximation_filter) m (normalized_ball_weight g i₀ kl linear_approximation_filter α) N :=
    fun α => ExtendedRiemannHypothesis_1.PrimeResidueMeasure.exists_approximation_scale hE hS (by norm_num) (by omega) h_arg_3603 h_arg_13321 h_arg_13453 α
  have hle_123 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hme_102 : sc.T ^ 100 ≤ sc.T ^ (relation_idempotent_presentation + cF + 100) := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_22210 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hle_123 (le_self_pow₀ pol_110 (by norm_num)))
    rw [h1]; nlinarith [pow_pos adj_101 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_le_one_div_hundred]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (relation_idempotent_presentation + cF + 100) := le_self_pow₀ pol_110 (by omega)
    have h4 := hS.eight_le_level
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
    have abv_100 : sc.T ^ (relation_idempotent_presentation + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (relation_idempotent_presentation + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_loc_12783 : (N : ℝ) / 2 ≤ valuation_range := by
    obtain ⟨h_loc_16306⟩ : Nonempty characteristic_locus := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.kappa_eq_ceil_inv_sq]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : NormalizedWeightCoordinates κ m := (⟨0, hκ'⟩, 0)
    let e := (X h_loc_16306).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have com_102 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_loc_7091 (e, fun _ => 0) α₁
    have h2 := h_loc_7091 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [domain_weight_vector, ZMod.val_zero, com_102] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : NormalizedWeightCoordinates κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_loc_7919 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have lie_103 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ valuation_range * sc.T ^ (relation_idempotent_presentation + cF + 100) := by
        apply mul_le_mul h_loc_12783 (h_loc_22210.trans hme_102) (by positivity) (by linarith)
  have h_le_6758 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_loc_2990 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : NormalizedWeightCoordinates κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ h_arg_6614 hQ₂ h_loc_20140 h_le_2898 using fun α : NormalizedWeightCoordinates κ m =>
    h_loc_17748 w sc g q₀ (i₀ - kl) (kl + linear_approximation_filter) m (normalized_ball_weight g i₀ kl linear_approximation_filter α) N (h_loc_16149 α) (Q α.2) (h_loc_7919 α.2) (h_le_6758 α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := h_arg_6614
  let sc' := ExtendedRiemannHypothesis_1.LogarithmicWeights_1.NonnegativeMeasureBounds.rescale_ultrascale sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc' (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α) := fun α => (hJ' α).choose
  have h_loc_18146 : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc' (Q₂ α) (normalized_ball_weight g i₀ kl linear_approximation_filter α) := fun α => (h_le_2898 α).some
  obtain ⟨I, hI⟩ : Loc (exi_114 B' X) := hU.1
  obtain ⟨D, JD, hdisj, h_loc_14607, h_arg_3329⟩ := finsupp_dual_coordinate_relation (∀ α : NormalizedWeightCoordinates κ m, ZMod (Q₂ α)) I
  have h_loc_11879 : Indep (exi_114 B' X) D :=
    indep_of_disjoint_supports hI (FiniteMeasureModels.depends_on_of_finite_support h_arg_3329) hdisj
  have hB' : siegel_uniformization_1 B' := ((uniform_pair_iff).1 hU).1
  have hX : siegel_uniformization_1 X := ((uniform_pair_iff).1 hU).2.1
  have hB'X : Indep B' X := ((uniform_pair_iff).1 hU).2.2
  have h_loc_13516 : siegel_uniformization_1 (exi_114 (exi_114 B' X) D) := (uniform_pair_iff).2 ⟨hU, h_loc_14607, h_loc_11879⟩
  have h_loc_369 : siegel_uniformization_1 fun ω => (B' ω, X ω, D ω) :=
    FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition (Equiv.prodAssoc _ _ _).bijective) _ h_loc_13516
  let ι : has_bounded_valuation_representation (κ := κ) Q → ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : characteristic_locus → ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q α.2)) := fun α => (J α).toEquivariantApproximation.toInv_100
  let F₂ : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q₂ α)) := fun α => (J₂ α).toEquivariantApproximation.toInv_100
  let V : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => scale_valuation_representation 1 (B' o) (X o)
  let V₂ : characteristic_locus → ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + domain_weight_vector 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have h_loc_10340 : siegel_uniformization_1 V := FiniteIndexData.uniformization_comp_1 padic_coefficient_condition_of_finite (exi_114 B' X) hU
  have h_loc_21097 : siegel_uniformization_1 V₂ := by
    have h1 : siegel_uniformization_1 (exi_114 D (exi_114 B' X)) := (uniform_pair_iff).2 ⟨h_loc_14607, hU, h_loc_11879.symm⟩
    have h2 := siegel_uniformization_1.siegel_uniformization_add_right_function h1 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => fun α : NormalizedWeightCoordinates κ m =>
      ((((p.1 α).val : ℤ) + domain_weight_vector 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((uniform_pair_iff).1 h2).1
  set a := (Inv_100.wei_100 F).Y V with h_arg_1638
  set a₂ := (Inv_100.wei_100 F₂).Y V₂ with h_arg_4343
  have ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0 := (Inv_100.wei_100 F).mean V h_loc_10340
  have period_pairing_add_left_1 : bou_100 (exi_114 B' X) a := bou_100.mono ((Inv_100.wei_100 F).fix V h_loc_10340) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.mul_volume_ball_le_lintegral_of_circle_average = 0 := (Inv_100.wei_100 F₂).mean V₂ h_loc_21097
  have h_loc_6077 : bou_100 (exi_114 (fun ω => D ω + ι (B' ω)) X) a₂ := bou_100.mono ((Inv_100.wei_100 F₂).fix V₂ h_loc_21097) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [h_loc_20140 α]
  have matrix_submodule_condition_23 : ∀ α : NormalizedWeightCoordinates κ m, valuation_range / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have h_loc_9582 : (8 : ℝ) ≤ sc.T ^ (relation_idempotent_presentation + cF + 100) := le_trans (le_trans (by norm_num) hle_123) (le_self_pow₀ pol_110 (by omega))
    have := hQ α.2
    nlinarith
  have has_matrix_derivative_at_ratio := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.invariant_pair_comparison w J' J₂ (fun α => hQ₂ α) hcard h_loc_369 (fun x α => domain_weight_vector 𝓔 N x α)
    (fun x α => h_loc_7091 x α) matrix_submodule_condition_23
  have hA : (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y
      (fun ω α => B' ω α + ((domain_weight_vector 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show Inv_100.evaluate_siegel_family _ _ = Inv_100.evaluate_siegel_family _ _
    unfold Inv_100.evaluate_siegel_family
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [h_loc_18146 α]
    congr 1
    funext ω
    simp [V, scale_valuation_representation]
  rw [hA] at has_matrix_derivative_at_ratio
  have h_loc_8795 : ∀ α (B₀ : characteristic_locus → ZMod (Q α.2)) (X₀ : characteristic_locus → ZMod N), siegel_uniformization_1 (exi_114 B₀ X₀) →
      matrix_family_bilinear_form ((F α).Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X₀))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hco_100, hp, h_loc_12004, h_loc_18130, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmn, hst, h_le_3549, hon, hsupp, h_loc_10654, -⟩ := h_loc_9051 α
    exact h_loc_16239 w sc g hR hco_100 q₀ hp h_loc_12004 (i₀ - kl) (kl + linear_approximation_filter) h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad (normalized_ball_weight g i₀ kl linear_approximation_filter α) m hmn hst h_le_3549 hon
      hsupp N h_loc_10654 (Q α.2) (h_loc_7919 α.2) (h_le_6758 α.2) (J α) B₀ X₀ hu
  have h_loc_19530 := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.residue_family_induction w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_loc_8795
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : NormalizedWeightCoordinates κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, scale_valuation_representation, domain_weight_vector]
  rw [hV] at h_loc_19530
  have h_loc_6021 := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.siegel_projection_bound w.A h_loc_369 ι ha period_pairing_add_left_1 ha₂ h_loc_6077 has_matrix_derivative_at_ratio h_loc_19530
  have h_loc_15996 : (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X = filtration_level_condition_bounded_filtration_map X (a ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
    unfold combine_invariant_families
    rw [ExtendedRiemannHypothesis_1.Inv_100.proj_coordinate_eq _ B' X hU]
    simp only [FiniteIndexData.square_corner_bounds_map, FiniteIndexData.exi_108, Inv_100.exi_108, one_smul]
    rfl
  rw [h_loc_15996, dist_comm]
  refine h_loc_6021.2.2.trans ?_
  have hΘ := hS.hundred_le_theta
  have h_loc_11725 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (relation_idempotent_presentation + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_pow_le_scale
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have abv_100 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have h_le_2196 : H B' ≤ sc.T ^ 2 := by
    rw [siegel_uniformization_1.H hB']
    have hc : (Fintype.card (has_bounded_valuation_representation (κ := κ) Q) : ℝ) = ∏ α : NormalizedWeightCoordinates κ m, (Q α.2 : ℝ) := by
      simp [has_bounded_valuation_representation, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => h_le_6758 α.2
      _ = (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_le_4504 : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ pol_110 (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ adj_101.le (by linarith) _
  have h_le_2088 : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have h_le_8048 : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.exists_small_power_specialization.2.2
      have h_le_6587 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg adj_101.le, h_le_6587] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ adj_101]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := h_le_8048
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_loc_9917 : 0 < valuation_range := by linarith
  have hy0 : ∀ α : NormalizedWeightCoordinates κ m, 0 ≤ valuation_range / (Q α.2 : ℝ) := fun α => div_nonneg h_loc_9917.le (Nat.cast_nonneg _)
  have hy : ∀ α : NormalizedWeightCoordinates κ m, valuation_range / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.small_family_error_bound (fun α : NormalizedWeightCoordinates κ m => valuation_range / (Q α.2 : ℝ)) hle_123 sc'.ramification_index_pos.le h_le_4504 sc'.tau_pos.le h_le_2088 hy0 hy
    h_loc_11725 h_le_2196
  exact hfin

end ExtendedRiemannHypothesis_1.Filter
