module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
import P.UniformizationUnitProd_M02455
import P.BallScaleLe_M13136
import P.ExistsPrimeLeOfDerivativeDetNotMem_M73375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def modular_measure_condition : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : Inv_100 w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : Inv_100 w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le combine_residue_families_1 ξ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ FiniteIndexData.cartier_image_condition ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ FiniteIndexData.cartier_image_condition y (sc.G ^ 5) (sc.G ^ 31) o ∧
      siegel_scale_estimate sc τ' ξ (ultrafilter_prime_weight sc.n ϖ m k g f) ε ∧
      siegel_scale_estimate sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-(A : ℝ))

theorem exists_scale_exponents_of_log_estimate (h_loc_9143 : modular_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.hol_101 (Θ ^ (-(A : ℝ))) fun P =>
        observable_family_close (Θ ^ (-(A : ℝ))) (ultrafilter_prime_weight sc.n ϖ m k g f P) (prime_power_coordinate_1 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, h_loc_9143⟩ := h_loc_9143
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := h_loc_9143 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR h_loc_999 hG h_loc_22471 h_le_4697 he Θ r m k hm uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 hβ hη ϖ i₀ hi₀ h_loc_8597 hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, int_109, hZT, h_le_5803, hΛ, hτ, h_mem_2368, tangent_size_one_of_height_axioms, h_loc_10040, hQ, h_le_4437, hθ, h_cont_80, hle, ho,
    h_loc_11378, hyR, hξ, hy, congruent_one_pow, hε2⟩ := hc w sc g hR h_loc_999 hG h_loc_22471 h_le_4697 he Θ r m k hm uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 hβ hη ϖ i₀
      hi₀ h_loc_8597 hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have h_mem_2080 := fun P => ultrafilter_prime_weight_equiv (w := w) sc.n ϖ m k g hf P
  have h_loc_18099 := fun P => finite_ball_degree_estimate (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := ContainsSpecialLinear_1.ultrascale_log_error_bound (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) h_loc_22471 he hΛ int_109 hZT
    h_le_5803 hτ h_mem_2368 h_cont_80 (fun _ => tangent_size_one_of_height_axioms) (fun _ => h_loc_10040) (fun _ => hQ) (fun _ => h_le_4437) _ hθ hle ho h_loc_11378 hyR h_mem_2080 h_loc_18099 hξ hy
  have h_ne_zero_1198 : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold indexed_polynomial_family_parameter_condition.hol_101 at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans congruent_one_pow)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨h_loc_14536, h_mem_1963⟩ => ⟨h_loc_14536, fun hP => h_mem_1963 ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine observable_family_close_bound r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [ultrafilter_prime_weight, prime_power_coordinate_1, dif_neg h7, dist_self]
    exact h_ne_zero_1198.le

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
