module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsCompatibleParameterFibers_M89922
public import P.IntervalIndexUnique_M29538
public import P.PrimeIntervalExponentialBound_M70164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBounds_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_common_modulus_approximation_4 (hH : galois_field_measure_condition) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 B X) →
      matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B o) (X o)))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, h_loc_16239⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_2990 J B X hU
  have hε := hS.ε_pos
  have h_loc_6123 : (10 : ℝ) ≤ C := by exact_mod_cast hC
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
    fun α => ExtendedRiemannHypothesis_1.PrimeResidueMeasure.exists_approximation_scale hE hS hC (by omega) h_arg_3603 h_arg_13321 h_arg_13453 α
  have hle_123 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hme_102 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_22210 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hle_123 (le_self_pow₀ pol_110 (by norm_num)))
    rw [h1]; nlinarith [pow_pos adj_101 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.epsilon_le_one_div_hundred]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
    have h4 := hS.eight_le_level
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hle_123
    have abv_100 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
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
      _ ≤ valuation_range * sc.T ^ c := by
        apply mul_le_mul h_loc_12783 (h_loc_22210.trans hme_102) (by positivity) (by linarith)
  have h_le_6758 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_loc_2990 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_loc_8795 : ∀ α (B₀ : characteristic_locus → ZMod (Q α.2)) (X₀ : characteristic_locus → ZMod N), siegel_uniformization_1 (exi_114 B₀ X₀) →
      matrix_family_bilinear_form ((J α).toEquivariantApproximation.toInv_100.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X₀))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hco_100, hp, h_loc_12004, h_loc_18130, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmn, hst, h_le_3549, hon, hsupp, h_loc_10654, -⟩ := h_loc_9051 α
    exact h_loc_16239 w sc g hR hco_100 q₀ hp h_loc_12004 (i₀ - kl) (kl + linear_approximation_filter) h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad (normalized_ball_weight g i₀ kl linear_approximation_filter α) m hmn hst h_le_3549 hon
      hsupp N h_loc_10654 (Q α.2) (h_loc_7919 α.2) (h_le_6758 α.2) (J α) B₀ X₀ hu
  have h_loc_19530 := ExtendedRiemannHypothesis_1.PrimeResidueMeasure.residue_family_induction w (fun α => (J α).toEquivariantApproximation.toInv_100) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_loc_8795
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : NormalizedWeightCoordinates κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => scale_valuation_representation 1 (B o) (X o) := by
    funext ω α
    simp [scale_valuation_representation, domain_weight_vector]
  rw [hV] at h_loc_19530
  have hΘ := hS.hundred_le_theta
  have h_loc_11725 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_pow_le_scale
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have abv_100 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := h_loc_19530
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right h_loc_11725 (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBounds_4
