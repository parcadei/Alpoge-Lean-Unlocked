module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.AdmissibleScalePowBound_M81134
public import P.PowerLeScale_M52634
public import P.FiniteBallConditionOfLe_M17259
public import P.ObservableClosePrimePower_M06942
public import P.CoordinateComplexityLe_M40280
public import P.DisjointOfIndexNe_M97479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.FiniteIntersectionMeasure
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

private theorem neg_mul_error_le_rpow_1 {sc : RationalUltrascale} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (h_loc_18456 : Θ ^ c ≤ sc.T) : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3767 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans h_loc_18456
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul h_le_3767.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [Real.rpow_neg adj_101.le, Real.rpow_neg h_le_3767.le]
  exact inv_anti₀ (by positivity) h2

private theorem sqrt_error_le_neg_rpow {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (prime_bound_le : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have h_le_3767 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg h_le_3767.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul h_le_3767.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg h_le_3767.le, ← Real.rpow_add h_le_3767]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with h_arg_9824
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_le_3767 _
  have prime_measure_eq_3 : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have h_le_1350 : 10000 ≤ Θ ^ 2 := by nlinarith
    have h_le_4227 : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right h_le_4227 (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem admissible_scale_power_bound (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.hol_101 (Θ ^ (-(A : ℝ))) fun P =>
        observable_family_close (Θ ^ (-(A : ℝ))) (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P)
          (fun E => ultrafilter_prime_weight sc.n ϖ (r - k) k g f P (residue_vector_transform k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := admissible_scale_pow_bound hTS h_mem_412
  obtain ⟨c₂, h₂⟩ := power_le_scale
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_loc_3961 h_loc_18083 h_loc_18456 h_loc_24771 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_2083).trans hG
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have nor_101 : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_24499 : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ h_mem_2083 h).trans hG
  have h_mem_1086 : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ continuous_matrix_eq h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_5806 h).trans h_loc_18456
  have mem_theta_addition_law_iff : ∀ c', c' ≤ max c₁ c₂ → FiniteMeasureScaleBounds c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h)), hR.1.2⟩, AdmissibleScale.finite_ball_condition_of_le hR.2 pol_110 h⟩
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) h_loc_18456
  obtain ⟨h_loc_1916, h_ne_zero_1094, hP⟩ := PrimeMeasureIntegration.prime_measure_scale_estimate_3 w.exists_int_of_linear_tests nor_101 hW h_loc_3961 theta_pow_le_scale_1 h_loc_24771 hK hϖ hf ht
  generalize hm : r - k = m
  have uniform_intermediate_valuation_condition_1 : m + k = r := by omega
  obtain ⟨δ, kl, prime_bound_le, h_ne_zero_893, h_loc_21951⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.hol_101 δ fun P => observable_family_close δ (ultrafilter_prime_weight sc.n ϖ m k g f P)
        (prime_power_coordinate_1 (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨prime_power_residue_family_condition.neg_mul_error_bound sc 6, 0, Real.rpow_nonneg adj_101.le _, neg_mul_error_le_rpow_1 A h_le_5806 h_loc_24499 h_loc_18456,
        h₂ w sc g (mem_theta_addition_law_iff c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (h_mem_1086 c₂ hc₂) Θ _ h1 hrn h_loc_3961 h_loc_18083 (mΘ c₂ hc₂) h_loc_24771 hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (mem_theta_addition_law_iff c₁ (le_max_left _ _)) (AdmissibleScale.finite_ball_condition_of_le hW pol_110 hc₃) (mG c₃ hc₃) hT (h_mem_1086 c₃ hc₃) he Θ r m k hpos
          uniform_intermediate_valuation_condition_1 hrn h_loc_3961 h_loc_18083 (mΘ c₃ hc₃) h_loc_24771 hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have h_loc_14902 : ∀ P ∈ sc.ω.S, sign_order_distance (P : ℕ) sc.n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) ≤
      72 * Θ ^ 4 := by
    intro P h_loc_14536
    obtain ⟨-, hB, -⟩ := hP P h_loc_14536
    refine (PrimeMeasureIntegration.coordinate_complexity_le hB uniform_intermediate_valuation_condition_1).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) h_loc_1916 form_nonneg_of_mem (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold indexed_polynomial_family_parameter_condition.hol_101 at h_loc_21951 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (h_loc_21951.trans (h_ne_zero_893.trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 (by push_cast; linarith))))
  intro P h_loc_542
  simp only [Finset.mem_filter] at h_loc_542 ⊢
  refine ⟨h_loc_542.1, fun hQ => h_loc_542.2 ?_⟩
  obtain ⟨h_loc_13194, hB, h_loc_13721⟩ := hP P h_loc_542.1
  have hA := PrimeMeasureIntegration.prime_ball_bound_of_rank_lt (w := w) uniform_intermediate_valuation_condition_1 hrn (sc.ω.seven_le_mem P h_loc_542.1) h_loc_13194 sc.one_le_parameter h_ne_zero_1094 hB h_loc_13721 prime_bound_le hQ
  exact fun E E' hu => (hA E E' hu).trans (sqrt_error_le_neg_rpow A h_loc_18083 (h_loc_14902 P h_loc_542.1) prime_bound_le h_ne_zero_893)

end ExtendedRiemannHypothesis_1.Full_1.FiniteIntersectionMeasure
