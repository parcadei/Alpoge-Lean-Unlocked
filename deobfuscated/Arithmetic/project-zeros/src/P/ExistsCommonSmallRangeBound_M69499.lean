module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.DomainWeightCardinalityBound_M03709
public import P.DivLeNegMulError_M99889
public import P.FiltrationLevelSmul_M51800
public import P.DomainWeightFiberBound_M34272
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.UniformizationOfBijectiveAction_M14048
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteCoverMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem valuation_bound_of_exponent_le {x valuation_range q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : valuation_range * x ^ b ≤ q) : valuation_range * x ^ a ≤ q := by
  rcases le_total 0 valuation_range with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem standard_triple_lattice_point_1 : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem pow_five_le_small_rpow {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem scale_product_le_fifth_power {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_le_5806 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem geometric_fiber_weight_le_four (v : marked_geometric_fiber) : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
  cases v <;> norm_num [bounded_weighted_family_estimate]

theorem scale_errors_le_negative_power (sc : RationalUltrascale) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧ 100 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg adj_101.le _
  have h_loc_6446 : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul adj_101.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [h_loc_6446] at h; linarith
    · exact h2
  have h_loc_24277 : 0 < x := by linarith
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = x⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul adj_101.le]; congr 1; norm_num
  have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = (x ^ 27)⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul adj_101.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul adj_101.le]; congr 1; norm_num
  constructor
  · rw [integral_polynomial_hypothesis_of_aux_conditions, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) h_loc_24277]
    have h_loc_12469 : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h_loc_12469 hx0]
  · rw [integral_polynomial_hypothesis_of_aux_conditions, ← h_loc_6446, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ h_loc_24277.ne', one_mul]
    have h_loc_20038 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have h_loc_18083 : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem exists_common_small_range_bound {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have h_ne_zero_1094 : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have h_le_7418 : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT h_ne_zero_1094
    linarith
  have hne_106 : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_le_7418 (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hne_106 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end ExtendedRiemannHypothesis_1.Filter.FiniteCoverMeasure

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter.FiniteCoverMeasure

set_option maxHeartbeats 800000 in
theorem exists_modulus_approximation_constants (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : RationalUltrascale) (g' : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, denominator_growth_condition ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, valuation_range * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.InvariantPairApproximation sc' (2 ^ k i) (com_125.Cone.pri_103 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100))
        (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (20 * prime_power_residue_family_condition.neg_mul_error_bound sc' 5) := by
  obtain ⟨ch, hh⟩ := domain_weight_cardinality_bound
  obtain ⟨cs, hs⟩ := ModularFilterBounds.exists_uniform_residue_scale_exponent
  obtain ⟨_, cn, hn⟩ := exists_uniform_radius_constants hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter h_loc_18029 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 _ sc' g' hle_121 _ h_loc_10516 _ hβ' _ _ k hF h_loc_21077
    h_loc_23798 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := h_loc_18029.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have theta_pow_le_scale_1 : Θ ^ c ≤ sc.T := h_loc_18029.theta_pow_le_scale
  have h_le_4596 : Θ ^ c ≤ sc'.T := by rw [h_loc_10516]; exact theta_pow_le_scale_1
  have h_loc_22088 : sc.T ^ c ≤ g.β := hE.log_terms_le_fractional_powers.2.2.2.1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos.le; positivity)
  have h_loc_6679 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [h_loc_18029.radius_eq_scaled_exp]
    have := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (by linarith [g.beta_condition] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_ne_zero_1094 : 0 < (ϖ : ℝ) := by linarith [g.beta_condition]
  have h_loc_17148 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_1094
  have h_le_3822 : sc.T ≤ ϖ := by
    have h_loc_18083 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_thirtieth_power]
    linarith
  have h_le_5058 : sc'.T ≤ ϖ := by rw [h_loc_10516]; exact h_le_3822
  have h_le_6995 : (1 : ℝ) ≤ sc'.T := by rw [h_loc_10516]; exact pol_110
  have hm1 : 1 ≤ m := h_loc_18029.one_le_m
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_loc_18029.index_le_radius) h_loc_18029.r_le
  have h_loc_6687 : (κ : ℝ) ≤ Θ := h_loc_18029.kappa_le_theta
  have h_loc_19816 : (1 : ℝ) ≤ ϖ := le_trans pol_110 h_le_3822
  have h_le_6439 : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul h_loc_19816 h_le_6995 zero_le_one (by linarith)
    linarith
  have h_loc_15952 : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left h_le_6995 h_ne_zero_1094.le
    linarith
  have h_le_6758 : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [h_loc_10516]; push_cast; exact h_loc_21077 i
  have hQR : ∀ i, valuation_range * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact h_loc_23798 i
  have h_loc_16413 : ∀ i : Fin 3, Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i)))
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N))) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc' 5) := by
    intro i
    have ind_103 : marked_fiber_triple i = some (-1) ∨ marked_fiber_triple i = some (-2) ∨ marked_fiber_triple i = none := by
      fin_cases i <;> simp [marked_fiber_triple]
    have exh_100 : (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := pow_five_le_small_rpow (c := c) hΘ (by omega) h_le_4596
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h_loc_6687 (by linarith) (by positivity) (by linarith)
      linarith [scale_product_le_fifth_power hΘ]
    have hb : |((1 : ℤ) : ℝ)| * valuation_range * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact valuation_bound_of_exponent_le h_le_6439 (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (hle_121.mono (by omega)) 𝓔 valuation_range h_loc_7091 exh_100 (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ h_le_6439 (by omega))) h_le_6758 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (marked_fiber_triple i) ind_103
    exact FiniteIndexData.family_le_mono (FiniteIndexData.le_smul h (bounded_weighted_family_estimate (marked_fiber_triple i)))
      (mul_le_mul_of_nonneg_right (geometric_fiber_weight_le_four _) (error_bound_nonneg sc' 5))
  have continuous_matrix_eq : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ h_le_6439 (by omega)) hle_121.exi_138
  rw [hβ'] at continuous_matrix_eq
  obtain ⟨R', h_le_2760, h_loc_1580⟩ := exists_common_small_range_bound h_loc_19816 h_le_6995 continuous_matrix_eq
  have h_loc_11378 : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i)))
      (R' / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc' 2) := fun i =>
    hs w sc' g' (hle_121.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) h_le_4596) κ m hm1 h_loc_10017 h_loc_6687
      ϖ R' h_le_5058 h_le_2760 (fun i => 2 ^ k i) _ J (marked_fiber_triple i)
  have hyR : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N)))
      (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc' 2) := fun i =>
    rooted_direction_relation.finite_ball_family_bound (c := c) (by omega) h_loc_18029 hinj h_loc_7091 h_loc_15062 hR1 h_ne_zero_1094 h_loc_10516 (marked_fiber_triple i)
  have h_loc_11649 := FiniteIndexData.indexed_action_comparison zero_one_two_injective standard_triple_lattice_point_1 (by norm_num) h_loc_17148 h_loc_16413 h_loc_11378 hyR
  have h3 := FiniteIndexData.le_smul h_loc_11649 3
  have h_loc_19040 := hn w sc' g' (hle_121.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) h_le_4596)
    κ m hm1 h_loc_10017 h_loc_6687 ϖ R' h_le_5058 h_loc_15952 h_le_2760 h_loc_1580 (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ h_le_6439 (by omega))) h_le_6758 (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have h_loc_16001 : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [h_loc_16001] at h_loc_19040
  have hfin := FiniteIndexData.action_bound_of_square_error h3 h_loc_19040
  refine FiniteIndexData.family_le_mono hfin ?_
  have h_loc_13340 : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 (by omega)
      _ ≤ sc'.T := h_le_4596
  obtain ⟨a, b⟩ := scale_errors_le_negative_power sc' h_loc_13340
  have h_loc_13716 := neg_mul_error_bound_mono_1 sc' 4
  have h_loc_18083 : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_le_5058
  push_cast
  linarith

end ExtendedRiemannHypothesis_1.Filter
