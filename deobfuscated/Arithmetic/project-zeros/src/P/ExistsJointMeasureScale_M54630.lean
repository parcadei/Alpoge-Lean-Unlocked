module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.NegMulErrorLeRpow_M68876
public import P.Measure_Prime_M05460
public import P.NonnegOfInvariantApproximation_M63565
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_joint_measure_scale (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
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
          (ultrafilter_prime_weight sc.n ϖ r 0 g f P) := by
  obtain ⟨coordinate_field_const, hP⟩ := FiniteIntersectionMeasure.admissible_scale_power_bound hTS h_mem_412
  obtain ⟨h_mem_1919, hO⟩ := LocalOrder.order hTS h_mem_412
  refine ⟨max coordinate_field_const h_mem_1919, fun ce hce A => ?_⟩
  obtain ⟨A', h_arg_13602, h_loc_12522⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, h_loc_6147, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max h_loc_6147 h_arg_13602, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_loc_3961 h_loc_18083 h_loc_18456 h_loc_24771 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_2083).trans hG
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have mem_sup_multiples_iff : ∀ c' : ℕ, c' ≤ max h_loc_6147 h_arg_13602 → AdmissibleScale c' sc g sc.T := fun c' hc => AdmissibleScale.finite_ball_condition_of_le hW pol_110 hc
  have mG : ∀ c' : ℕ, c' ≤ max h_loc_6147 h_arg_13602 → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ h_mem_2083 hc).trans hG
  have h_mem_1086 : ∀ c' : ℕ, c' ≤ max h_loc_6147 h_arg_13602 → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ continuous_matrix_eq hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max h_loc_6147 h_arg_13602 → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ h_le_5806 hc).trans h_loc_18456
  have h_le_7967 := hP' w sc g (FiniteMeasureScaleBounds.mono (le_max_left _ _) hR) (mem_sup_multiples_iff _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (h_mem_1086 _ (le_max_left _ _)) he Θ r k h1 hk hrn h_loc_3961 h_loc_18083 (mΘ _ (le_max_left _ _)) h_loc_24771 hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact h_loc_12522 w sc g (FiniteMeasureScaleBounds.mono (le_max_right _ _) hR) (mem_sup_multiples_iff _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (h_mem_1086 _ (le_max_right _ _)) he Θ r k h1 hk hrn h_loc_3961 h_loc_18083 (mΘ _ (le_max_right _ _)) h_loc_24771 hβ hη ϖ i₀ hK hϖ f hf ht h_le_7967

end ExtendedRiemannHypothesis_1.Full_1
