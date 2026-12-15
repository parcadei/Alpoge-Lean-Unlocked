module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsCompatibleParameterFibers_M89922
public import P.IntervalIndexUnique_M29538
public import P.SmoothHomogeneousPresentation_M40442
public import P.PrimeIntervalExponentialBound_M70164
public import P.SquareCornerBounds_M08298
public import P.BilinearFormEqZeroOfIndep_M62066
public import P.FinsetSumCharacterCongr_M81169
public import P.BoundedParameterSetOfLoc_M68071
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeMeasureDensity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem common_modulus_family_estimate_2 (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)) (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q),
      siegel_uniformization_1 (fun o => (X₀ o, D o, B' o)) →
      matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)))
               (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => scale_valuation_representation 1 (B' o) (X₀ o))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 ∧
      matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)))
               (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₀) = 0 ∧
      matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)))
               (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) X₀)) =
        matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
                 (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => scale_valuation_representation 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, h_loc_16239⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_2990 J N₁ _ h_loc_11732 hN₁ X₀ D B' hU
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
  have h_loc_9051 : ∀ α : NormalizedWeightCoordinates κ m, ExtendedRiemannHypothesis_1.LogarithmicWeights_1.SmoothHomogeneousPresentation cF sc g q₀ (i₀ - kl) (kl + linear_approximation_filter) m (normalized_ball_weight g i₀ kl linear_approximation_filter α) N :=
    fun α => ExtendedRiemannHypothesis_1.PrimeResidueMeasure.exists_approximation_scale hE hS (by norm_num) (by omega) h_arg_3603 h_arg_13321 h_arg_13453 α
  have hle_123 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_le_one_div_hundred]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ pol_110 (by omega)
    have h4 := hS.eight_le_level
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
    have abv_100 : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_loc_12783 : (N : ℝ) / 2 ≤ valuation_range := by
    obtain ⟨h_loc_16306⟩ : Nonempty characteristic_locus := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.kappa_eq_ceil_inv_sq]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : NormalizedWeightCoordinates κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ h_loc_16306).1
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
  have h_loc_7919 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans h_loc_11732 (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) hle_123) (le_self_pow₀ pol_110 (by omega))
    have lie_103 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ valuation_range * sc.T ^ (cF + 100) := mul_le_mul h_loc_12783 h2 (by norm_num) (by linarith)
  have h_le_6758 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_loc_2990 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_loc_4441 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have hlo_156 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_le_one_div_hundred]
    have h_loc_14418 : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact h_arg_13453
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_14418 m) (pow_le_pow_right₀ hlo_156 hS.index_le_radius)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ pol_110 (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h_loc_11725 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.hundred_le_theta
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_pow_le_scale
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have abv_100 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => scale_valuation_representation 1 (B' o) (X₀ o)
  have hU' : siegel_uniformization_1 (exi_114 B' (exi_114 X₀ D)) := by
    let e : EquivariantDomainMap 𝓔 N × ((NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q) ≃ has_bounded_valuation_representation (κ := κ) Q × (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact FiniteIndexData.uniformization_comp_1 (precomp_bijective_preserves_fiber_condition e.bijective) _ hU
  have hV : siegel_uniformization_1 (exi_114 B'' (exi_114 X₀ D)) := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function hU' (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * domain_weight_vector 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : has_bounded_valuation_representation (κ := κ) Q))
    exact h
  obtain ⟨h_arg_5002, hXD, h_arg_2037⟩ := (uniform_pair_iff).1 hV
  obtain ⟨h_arg_12495, h_loc_14607, h_loc_2139⟩ := (uniform_pair_iff).1 hXD
  have h_loc_14593 : Indep B'' D := h_arg_2037.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.2)
  have h_loc_837 : Indep B'' X₀ := h_arg_2037.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.1)
  have h_loc_2368 : Indep X₀ (exi_114 B'' D) := (Indep.indep_pair_reassoc h_arg_2037 h_loc_2139).2
  have h_loc_13297 : siegel_uniformization_1 (exi_114 B'' D) := (uniform_pair_iff).2 ⟨h_arg_5002, h_loc_14607, h_loc_14593⟩
  let F : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q α.2)) := fun α => (J α).toEquivariantApproximation.toInv_100
  let reduction_coefficient : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_loc_19831 : siegel_uniformization_1 reduction_coefficient := by
    have h := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_13297 (fun d : NormalizedWeightCoordinates κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : has_bounded_valuation_representation (κ := κ) Q))
    exact ((uniform_pair_iff).1 h).1
  set f := (Inv_100.wei_100 F).Y reduction_coefficient with h_arg_849
  have hfN : mem_polar_cone_1 f := mem_polar_cone_of_action_eq_zero ((Inv_100.wei_100 F).mean reduction_coefficient h_loc_19831)
  have h_loc_22732 : bou_100 (exi_114 B'' D) f := bou_100.mono ((Inv_100.wei_100 F).fix reduction_coefficient h_loc_19831) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [reduction_coefficient, h.1, h.2])
  have h_le_7995 : Loc X₀ := h_arg_12495.1
  have h_loc_12512 : Loc B'' := h_arg_5002.1
  have h_loc_24610 : matrix_family_bilinear_form f (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₀) = 0 :=
    ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6.bilinear_form_eq_zero_of_indep_1 h_loc_2368.symm hfN h_loc_22732 (bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) h_le_7995)
  have h_le_6850 : bou_100 (exi_114 B'' D) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'') := bou_100.mono (bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) h_loc_12512)
    (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h; exact h.1)
  have h_loc_11630 : matrix_family_bilinear_form f (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B'' X₀)) = matrix_family_bilinear_form f (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'') := by
    rw [(independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_loc_837).1, binary_sum_comm, matrix_family_pairing_comm,
      PrimeAverages.pairing_add_of_indep h_loc_2368 (mem_polar_cone_of_local (W := w.A.toNormalizedMeasureAction) h_le_7995) (bounded_parameter_set_of_loc (W := w.A.toNormalizedMeasureAction) h_le_7995)
        h_le_6850 h_loc_22732, matrix_family_pairing_comm]
  have h_loc_8795 : ∀ α (B₀ : characteristic_locus → ZMod (Q α.2)) (Y₀ : characteristic_locus → ZMod N₁), siegel_uniformization_1 (exi_114 B₀ Y₀) →
      matrix_family_bilinear_form ((F α).Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound Y₀))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, hco_100, hp, h_loc_12004, h_loc_18130, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmn, hst, h_le_3549, hon, hsupp, -, -⟩ := h_loc_9051 α
    exact h_loc_16239 w sc g hR hco_100 q₀ hp h_loc_12004 (i₀ - kl) (kl + linear_approximation_filter) h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad (normalized_ball_weight g i₀ kl linear_approximation_filter α) m hmn hst h_le_3549 hon
      hsupp N₁ h_loc_4441 (Q α.2) (h_loc_7919 α.2) (h_le_6758 α.2) (J α) B₀ Y₀ hu
  have h_loc_19530 := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.residue_family_induction w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) h_loc_8795
  have h_loc_1837 : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = reduction_coefficient := by
    funext ω α
    simp [reduction_coefficient, combine_residue_families_1]
  rw [h_loc_1837] at h_loc_19530
  have h_loc_20135 : matrix_family_bilinear_form f (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    refine h_loc_19530.trans ?_
    have h1 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ adj_101.ne', one_mul]
      exact h_loc_11725.trans (le_self_pow₀ pol_110 (by norm_num))
    refine h1.trans ?_
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  exact ⟨h_loc_20135, h_loc_24610, h_loc_11630⟩

end ExtendedRiemannHypothesis_1.Filter.PrimeMeasureDensity
