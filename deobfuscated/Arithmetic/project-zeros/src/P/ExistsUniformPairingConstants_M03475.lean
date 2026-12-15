module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.EqZeroOfGridVanishing_M91130
public import P.ExistsUniformGrowthConstants_M35065
public import P.NNReal_Log_M26100
public import P.UltrascalePowerBounds_M06661
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem exists_uniform_pairing_constants (hH : com_125.galois_field_measure_condition) (hT : SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_arg_4863 : ℝ, 0 < h_arg_4863 ∧ ∀ CartierOperator : ℝ,
    ∃ C C' : ℝ, CartierOperator ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (CartierOperator + 2 * h_arg_4863) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h U : ℝ), FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (RootScaleBounds w sc h η β n (Fin ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (root_enumeration_certificate η n) ⌊Real.log ((n : ℝ) ^ (-h_arg_4863)) / η⌋
        (C' * h * Fintype.card (residue_configuration ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (residue_configuration ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (residue_configuration ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_arg_3977, hW⟩ := exists_uniform_growth_constants hH hT
  refine ⟨max h_arg_3977 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨h_arg_4863, h_lt_236, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨h_arg_4863, h_lt_236, fun CartierOperator => ?_⟩
  obtain ⟨C, PeriodGrowthBounds, h_le_745, h_le_3895⟩ := choice h_arg_4863 h_lt_236 CartierOperator
  obtain ⟨C', hC', hW⟩ := hW PeriodGrowthBounds
  refine ⟨C, C', h_le_745, hC', fun ϑ A theta_pos_1 => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A theta_pos_1
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, h_le_3895⟩ := h_le_3895 ϑ h₀ a theta_pos_1 hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, h_le_3895⟩ := h_le_3895 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, h_loc_24857, heq, h_arg_3235, h_loc_13984, h_le_3895⟩ :=
    h_le_3895 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, h_loc_24857, heq, h_arg_3235, h_loc_13984, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, linear_approximation_filter, rational_matrix_point_condition, R, W, hSt, le_theta_1, hR, log_size_le, hq₁, hq, h_arg_13116, h_loc_14161, hY, hK₁, hK₂⟩ :=
    h_le_3895 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl linear_approximation_filter rational_matrix_point_condition R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ le_theta_1 hR log_size_le hq₁ hq h_arg_13116 h_loc_14161 hY hU₁ hU₂ hN₁ hK₁ hK₂

end ExtendedRiemannHypothesis_1.Base
