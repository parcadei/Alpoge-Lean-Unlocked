module
public import P.ConcatenateIntervalsBound_M60849
public import P.ExistsPowerScale_M10947
public import P.FiniteMeasureScaleBoundsTransfer_M84872
public import P.BlockRadiusEstimate_M05768
public import P.UltrascaleModulusTransfer_M85908
public import P.PrimeWeightMajorantEstimate_M72183
public import P.SevenLeScale_M02033
public import P.NonnegOfInvariantApproximation_M63565
public import P.LargeModulusPrimeEstimate_M25402
public import P.ConeSumLeAdd_M07095
public import P.QuadraticScaleErrorEstimate_M98827
public import P.ApproximationErrorLeQuarterInv_M78018

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem galois_scale_parameter_transfer (hH : galois_field_measure_condition) (hC : galois_measure_condition_2) (hR : galois_number_field_condition_4) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (exists_common_period_mod_ideal : σ → Tow_100 g L) (iA is_term_binary_apply : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1) → (∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0) →
      (∀ α, (exists_common_period_mod_ideal α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (exists_common_period_mod_ideal α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (add_le_pow_add_succ : σ → ℕ) [∀ α, NeZero (add_le_pow_add_succ α)] (representation_mem_of_pair : ℕ) [NeZero representation_mem_of_pair],
      (∀ α, add_le_pow_add_succ α = (q₀ : ℕ) ^ (n' α + b)) → representation_mem_of_pair = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ representation_mem_of_pair →
    ∀ (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc₁ (add_le_pow_add_succ α) (g.ball_pair_weight (iA α) (is_term_binary_apply α)))
      (JB : ∀ α, w.InvariantPairApproximation sc representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))) (R ana_102 int_104 ε : ℝ),
      w.uniform_pair_approximation unit_scale_pair_approx R ana_102 ε → w.uniform_pair_approximation JB R int_104 ε → 1 ≤ R → R ^ c ≤ g.β → ana_102 ≤ sc.G → int_104 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuation_weight_1 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuation_weight_1 P) →
      (∀ P, 0 ≤ valuation_weight_1 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).local_exponent_sum_sub_correction (g.β * Real.exp (is_term_binary_apply α * g.η)) (s α P) P +
            ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).local_exponent_sum_sub_correction (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        ana_102 + int_104 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * valuation_weight_1 P * Real.sqrt z + valuation_weight_1 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨tot_100, h_loc_10714⟩ := hC
  obtain ⟨cN, hName⟩ := finite_measure_scale_bounds_transfer hH hR
  obtain ⟨pre_100, h_loc_122⟩ := exists_power_scale (tot_100 + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (tot_100 + 3) * (tot_100 + 3) := ⟨_, rfl⟩
  obtain ⟨c, h_arg_7033, h_loc_14917, h_loc_2334, h_arg_8433⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * tot_100 + 20 ≤ c ∧ pre_100 ≤ c ∧ cN ≤ c :=
    ⟨c₀ + pre_100 + cN + 20 * tot_100 + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_loc_2635 q₀ hq₀ σ _ _ hσ L exists_common_period_mod_ideal iA is_term_binary_apply hK h_loc_5586 h_loc_1265 h_finite_124 h_ne_zero_900 h_arg_7329
    n' b k z hn' hk hb h_arg_9983 h_loc_22265 h_loc_16434 add_le_pow_add_succ _ representation_mem_of_pair _ hlo_100 h_loc_18040 h_arg_10453 unit_scale_pair_approx JB R ana_102 int_104 ε h_loc_6093 h_loc_24806 hR1 h_arg_7552 hDA h_loc_16078 hε0 congruent_one_pow
    Ps hPs s valuation_weight_1 hs h_arg_2836 h_arg_4051
  rcases isEmpty_or_nonempty σ with h_loc_19962 | h_ne_zero_434
  ·
    have h_ne_zero_861 := uniform_pair_approximation.nonneg_of_invariant_approximation w h_loc_6093
    have hB0 := uniform_pair_approximation.nonneg_of_invariant_approximation w h_loc_24806
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have h_mem_2316 : pre_100 ≤ c := by nlinarith
  have hle_103 : cN ≤ c := by nlinarith
  obtain ⟨sc', h_arg_2488, h_arg_11692, h_arg_317, h'Y, h'T, h_arg_10102, h_arg_9024, h_arg_5678, h'e, h_arg_9940, h_arg_10078, h_arg_5933, h_arg_9086⟩ :=
    h_loc_122 sc g (FiniteMeasureScaleBounds.mono h_mem_2316 h_loc_2635)
  obtain ⟨rational_scale, h_arg_3792, h_arg_7580, h_arg_8299, h_arg_2896, h_arg_13730, h_arg_934, h_arg_4750, h_arg_13287, h_arg_2068, h_arg_4238, h_arg_8731, h_arg_122, h_arg_3663⟩ :=
    h_loc_122 sc₁ g (FiniteMeasureScaleBounds.mono h_mem_2316 (FiniteMeasureScaleBounds.ball_scale_congr h_loc_2635 hω hT he hτ hlo hY))
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith only [sc.hundred_le_thirtieth_power]
  have h_le_6995 : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ pol_110
  have h_loc_19064 : (1 : ℝ) ≤ rational_scale.T := by rw [h_arg_13730, hT]; exact one_le_pow₀ pol_110
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ pol_110 (by norm_num)
  have h_le_2612 : sc₁.T ≤ rational_scale.T := by rw [h_arg_13730, hT]; exact le_self_pow₀ pol_110 (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.ramification_index_pos.le (one_le_pow₀ h_le_6995)) h_arg_9940
  have h_le_4199 : sc₁.e ≤ rational_scale.e := le_trans (le_mul_of_one_le_left sc₁.ramification_index_pos.le (one_le_pow₀ h_loc_19064)) h_arg_4238
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]) (one_le_pow₀ h_le_6995)) h_arg_10078
  have h_le_7655 : sc₁.G ≤ rational_scale.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.hundred_le_thirtieth_power, sc₁.cubic_splitting_bound]) (one_le_pow₀ h_loc_19064)) h_arg_8731
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_2635.2.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by linarith only [sc.seven_le_scale]
  have nor_101 : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have h_le_902 : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have analytic_polynomial_condition_of_special_linear : 0 < g.β := g.beta_condition
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have h_le_4992 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.hundred_le_thirtieth_power]
    have polynomial_relation_iff : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [h_le_1699, h_le_4992]
    nlinarith only [hx, polynomial_relation_iff, mul_le_mul_of_nonneg_left polynomial_relation_iff hx]
  have h_loc_22929 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * representation_mem_of_pair := by
    rw [h'Y, h_arg_11692]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := h_le_902 _ (pow_nonneg h_mem_1528 _)
      _ ≤ g.β⁻¹ * representation_mem_of_pair := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 nor_101) (pow_nonneg h_mem_1528 _)) h_arg_10453
      _ ≤ sc'.τ * representation_mem_of_pair := by gcongr
  have h_loc_17768 : ∀ α, (add_le_pow_add_succ α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [hlo_100 α]; push_cast; ring
  have h_le_201 : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ add_le_pow_add_succ α := fun α => by
    rw [h_loc_17768 α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ h_mem_2083 (by omega)
    have h2 := le_trans h1 hb
    have h3 := h_arg_9983 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have h_loc_14160 : ∀ α, 10 * rational_scale.Y ^ rational_scale.n ≤ rational_scale.τ * add_le_pow_add_succ α := fun α => by
    rw [h_arg_2896, h_arg_7580, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := h_le_902 _ h_mem_1528
      _ ≤ g.β⁻¹ * add_le_pow_add_succ α := by gcongr; exact h_le_201 α
      _ ≤ rational_scale.τ * add_le_pow_add_succ α := by gcongr
  have hA' : ∀ α, ∃ J' : w.InvariantPairApproximation rational_scale (add_le_pow_add_succ α) (g.ball_pair_weight (iA α) (is_term_binary_apply α)), J'.Y = (unit_scale_pair_approx α).Y := fun α =>
    FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (unit_scale_pair_approx α) h_arg_3792 h_arg_7580 h_arg_8299 h_arg_2896 h_le_2612 h_le_4199 h_le_7655 h_arg_934 (h_loc_14160 α)
  choose h_arg_4566 h_mem_2414 using hA'
  have hB' : ∀ α, ∃ J' : w.InvariantPairApproximation sc' representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α)), J'.Y = (JB α).Y := fun α =>
    FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (JB α) h_arg_2488 h_arg_11692 h_arg_317 h'Y hTT' hee' hGG' h_arg_10102 h_loc_22929
  choose h_arg_2516 h_loc_3259 using hB'
  have hSA : ∀ α, ∃ J' : w.InvariantPairApproximation rational_scale (add_le_pow_add_succ α) (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).concatenate_intervals, J'.Y = (unit_scale_pair_approx α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w (h_arg_4566 α) (g.concatenate_eq_ball_pair_weight (h_loc_1265 α).2.2).symm
    exact ⟨J', hJ'.trans (h_mem_2414 α)⟩
  choose h_arg_12325 h_arg_6495 using hSA
  have hSB : ∀ α, ∃ J' : w.InvariantPairApproximation sc' representation_mem_of_pair ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).concatenate_intervals, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w (h_arg_2516 α)
      ((exists_common_period_mod_ideal α).concatenate_eq_measure_profile (le_trans (h_loc_1265 α).2.1 (h_loc_1265 α).2.2)).symm
    exact ⟨J', hJ'.trans (h_loc_3259 α)⟩
  choose h_arg_5085 h_arg_1170 using hSB
  set N : ℕ := ⌈sc'.T ^ tot_100⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (σ × Fin N → ZMod representation_mem_of_pair) ∅
  set CompatibleTorsionAction : σ × Fin N → characteristic_locus → ZMod representation_mem_of_pair := fun k ω => E ω k with hLc
  have h_loc_13152 : siegel_uniformization_1 fun ω k => CompatibleTorsionAction k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with h_mem_2487
  haveI h_lt_65 : ∀ α, NeZero (representation_mem_of_pair / add_le_pow_add_succ α) := fun α => ⟨(Nat.div_pos (by rw [hlo_100 α, h_loc_18040]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A := local_divisor_spaces_1 Ps (fun P => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (((CompatibleTorsionAction k ω).val : ZMod (P : ℕ)), (CompatibleTorsionAction k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith only [sc.hundred_le_thirtieth_power]
  have h_loc_19548 : 20 * tot_100 + 1 ≤ c := by omega
  have h_le_7568 : 20 * tot_100 ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have h_loc_6026 : sc'.T ^ tot_100 ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ h_loc_18580.le (le_mul_of_one_le_left h_loc_18580.le h_le_1699) _)
      (pow_le_pow_right₀ h_mem_2083 (by omega))
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith only [sc.seven_le_scale]
  have h_le_4740 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [h_arg_11692]
    simp only [Tow_100.rank_one_bounds_1, Tow_100.linear_functional_bound_of_thresholds]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((exists_common_period_mod_ideal α).anti (Nat.zero_le i)) (h_arg_7329 α))
    · exact Nat.zero_le _
  have h_loc_12845 : ∀ α, ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).rooted_direction_relation (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [Tow_100.rank_one_bounds_1] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.inv_sq_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_condition.le
    · exact absurd rfl hf
  have h_loc_13074 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ tot_100 ≤ representation_mem_of_pair := by
    intro _
    rw [h'Y, h_arg_11692, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ tot_100 ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.beta_condition (by positivity)).le hb20 tot_100)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_2083 h_le_7568)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg h_mem_1528 _)) h_arg_10453
  have h_le_1475 : ∀ _ : σ, Real.log representation_mem_of_pair ≤ z := by
    intro _; rw [h_loc_18040]; push_cast; rw [Real.log_pow]; exact h_loc_22265
  have h_loc_8439 : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_4740)) h_loc_22265
  have hle_100 : z ≤ sc'.T := le_trans h_loc_16434 hTT'
  have h_loc_22470 : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_arg_7552
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.beta_condition.le h_le_6995
      _ ≤ (g.β * sc'.T) ^ (tot_100 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 h_le_6995) (by omega)
      _ ≤ sc'.G := h_arg_5933
  have h_le_4527 : int_104 ≤ sc'.G := le_trans h_loc_16078 hGG'
  have h_loc_5753 : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have h_le_6804 : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [h_mem_2487]
  have h_le_8036 : ∀ α, sc'.T ^ tot_100 ≤ Ω α := fun α => by
    rw [h_le_6804 α]
    exact le_trans h_loc_6026 (le_trans (le_mul_of_one_le_left (by positivity) h_le_6454) (h_arg_9983 α))
  have h_loc_12415 : ∀ α, (Ω α : ℝ) * sc'.T ^ tot_100 ≤ representation_mem_of_pair := fun α => by
    rw [h_le_6804 α, h_loc_18040]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ tot_100 ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans h_loc_6026 hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ h_le_4740 (hk α)
  have h_loc_14481 : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.beta_condition.le h_loc_18580 hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.beta_condition.le)⟩
  have h_loc_17465 : sc'.T ^ tot_100 ≤ N := Nat.le_ceil _
  have h_loc_5238 : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ tot_100 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ tot_100 := one_le_pow₀ h_le_6995
    have h3 : sc'.T ^ tot_100 * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ pol_110 (by omega)
    have h4 : 2 * sc'.T ^ tot_100 ≤ sc'.T ^ tot_100 * sc.T := by nlinarith only [h2, sc.hundred_le_thirtieth_power]
    linarith only [h1, h2, h3, h4, h_loc_2635.2.2.2.1]
  have h_loc_12726 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [h_loc_8439]
  have h_loc_2730 : siegel_uniformization_1 fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω, (0 : Fin 1)) := by
    have := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_13152 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod representation_mem_of_pair) (Fin 1)).symm)
    exact this
  have h_loc_59 : rational_scale.T = sc'.T := by rw [h_arg_13730, h'T, hT]
  have hfA : ∀ α i, (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).f i ≤ rational_scale.n := by
    intro α i; rw [h_arg_7580, h1]; simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices]; split_ifs <;> omega
  have h_loc_11612 : ∀ α, (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).rooted_direction_relation (g.β * Real.exp (is_term_binary_apply α * g.η)) := by
    intro α i _ _ hf
    simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (is_term_binary_apply α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.inv_sq_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_condition.le
    · exact absurd rfl hf
  have h_le_2245 : ∀ α, rational_scale.Y ^ rational_scale.n * (g.β * rational_scale.T) ^ tot_100 ≤ add_le_pow_add_succ α := by
    intro α
    rw [h_arg_2896, h_arg_7580, h1, hY, pow_one, h_loc_59, h_loc_17768 α]
    have hb20 : (g.β * sc'.T) ^ tot_100 ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.beta_condition (by positivity)).le this tot_100)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_2083 (by omega))
    have h_loc_4191 : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right h_mem_1528 (one_le_pow₀ h_mem_2083)) (h_arg_9983 α)
    exact mul_le_mul h_loc_4191 (le_trans hb20 hb) (by positivity) (by positivity)
  have h_le_7206 : ∀ α, Real.log (add_le_pow_add_succ α) ≤ z := by
    intro α
    rw [hlo_100 α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg h_le_4740)) h_loc_22265
  have h_le_2773 : R ≤ rational_scale.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_arg_7552
      _ ≤ g.β * rational_scale.T := le_mul_of_one_le_right g.beta_condition.le h_loc_19064
      _ ≤ (g.β * rational_scale.T) ^ (tot_100 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 h_loc_19064) (by omega)
      _ ≤ rational_scale.G := h_arg_122
  have h_le_7607 : ana_102 ≤ rational_scale.G := le_trans (hG ▸ hDA) h_le_7655
  have h_loc_4082 : ∀ α, (Ω α : ℝ) * rational_scale.T ^ tot_100 ≤ add_le_pow_add_succ α := fun α => by
    rw [h_le_6804 α, h_loc_17768 α, h_loc_59]
    exact mul_le_mul_of_nonneg_left (le_trans h_loc_6026 hb) (by positivity)
  have hdvd : ∀ α, add_le_pow_add_succ α ∣ representation_mem_of_pair := fun α => by rw [hlo_100 α, h_loc_18040]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, add_le_pow_add_succ α * (representation_mem_of_pair / add_le_pow_add_succ α) = representation_mem_of_pair := fun α => Nat.mul_div_cancel' (hdvd α)
  have h_loc_4177 : ∀ α, Real.log ((representation_mem_of_pair / add_le_pow_add_succ α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((representation_mem_of_pair / add_le_pow_add_succ α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (h_le_1475 α)
  have hme_110 : siegel_uniformization_1 fun ω (k : σ × Fin N) => (change_modulus (add_le_pow_add_succ k.1) (CompatibleTorsionAction k) ω, finite_residue_map (add_le_pow_add_succ k.1) (representation_mem_of_pair / add_le_pow_add_succ k.1) (CompatibleTorsionAction k) ω) :=
    uniform_linear_family_estimate (fun k => add_le_pow_add_succ k.1) (fun k => representation_mem_of_pair / add_le_pow_add_succ k.1) (fun k => hmul k.1) CompatibleTorsionAction h_loc_13152
  have h_loc_3322 : ∀ α, Ω α ∣ add_le_pow_add_succ α := fun α => by rw [hlo_100 α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨shifted_entries_eq_blocks, h_arg_5338, h_arg_2799, h_arg_4734⟩ := h_loc_10714 w sc' g (FiniteMeasureScaleBounds.mono (by omega) h_arg_9086) σ hσ'
    (fun α => (exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) h_loc_12845
    (fun _ => representation_mem_of_pair) z h_loc_13074 h_le_1475 hle_100 h_arg_5085 R int_104 ε (uniform_pair_approximation.compare_pair_approximations w h_arg_1170 h_loc_24806) hR1 h_loc_22470
    h_le_4527 hε0 congruent_one_pow Ω h_loc_5753 h_le_8036 (fun α => h_loc_12415 α) Ps h_loc_14481 s valuation_weight_1 hs' h_arg_2836 h_arg_4051 N
    h_loc_17465 h_loc_5238 (fun _ => 1) h_loc_12726 CompatibleTorsionAction (fun _ _ => (0 : Fin 1)) h_loc_2730 ν rfl
    (fun P hP => local_component_eq _ hP)
  obtain ⟨shi_101, h_arg_9263, h_arg_6709, h_arg_12356⟩ := h_loc_10714 w rational_scale g (FiniteMeasureScaleBounds.mono (by omega) h_arg_3663) σ (h_loc_59 ▸ hσ')
    (fun α => g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) hfA (fun α => g.β * Real.exp (is_term_binary_apply α * g.η)) h_loc_11612
    add_le_pow_add_succ z h_le_2245 h_le_7206 (h_loc_59 ▸ hle_100) h_arg_12325 R ana_102 ε (uniform_pair_approximation.compare_pair_approximations w h_arg_6495 h_loc_6093) hR1 h_le_2773
    h_le_7607 hε0 congruent_one_pow Ω h_loc_5753 (h_loc_59 ▸ h_le_8036) h_loc_4082 Ps (h_loc_59 ▸ h_loc_14481) s valuation_weight_1 (h_loc_59 ▸ hs') h_arg_2836 h_arg_4051 N
    (h_loc_59 ▸ h_loc_17465) h_loc_5238 (fun α => representation_mem_of_pair / add_le_pow_add_succ α) h_loc_4177
    (fun k => change_modulus (add_le_pow_add_succ k.1) (CompatibleTorsionAction k)) (fun k => finite_residue_map (add_le_pow_add_succ k.1) (representation_mem_of_pair / add_le_pow_add_succ k.1) (CompatibleTorsionAction k)) hme_110 ν rfl
    (fun P hP => by
      rw [local_component_eq _ hP]
      congr 2
      funext transfer_of_algebraic_independent_images
      congr 1
      exact (valuation_matrix_residue_condition _ _ (hmul transfer_of_algebraic_independent_images.1) (h_loc_3322 transfer_of_algebraic_independent_images.1) (Nat.pos_of_ne_zero (by have := h_loc_5753 transfer_of_algebraic_independent_images.1; omega)) (CompatibleTorsionAction transfer_of_algebraic_independent_images)).symm)
  have h_le_5670 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 h_arg_8433
  have h_loc_23623 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ h_loc_18580.le (le_mul_of_one_le_left h_loc_18580.le h_le_1699) cN) (le_trans h_le_5670 h)
  replace h_loc_23623 := h_loc_23623 b hb
  have h_le_5585 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_le_5670 h_mem_1528) (h_arg_9983 α)
  have h_le_371 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ representation_mem_of_pair :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 (Nat.mul_le_mul_right _ h_arg_8433)) (pow_nonneg h_mem_1528 _))
      h_arg_10453
  have h_loc_4948 := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (FiniteMeasureScaleBounds.mono hle_103 h_loc_2635) q₀ hq₀ L (exists_common_period_mod_ideal α) (iA α)
    (is_term_binary_apply α) hK h_loc_5586 (h_loc_1265 α).1 (h_loc_1265 α).2.1 (h_loc_1265 α).2.2 (h_finite_124 α) (h_ne_zero_900 α) (h_arg_7329 α) (n' α) b k z (hn' α) (hk α)
    h_loc_23623 (h_le_5585 α) h_loc_22265 h_loc_16434 (add_le_pow_add_succ α) representation_mem_of_pair (hlo_100 α) h_loc_18040 h_le_371 (unit_scale_pair_approx α) (JB α)
  choose S hS using h_loc_4948
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set extension_submodule_1 : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1) with h_le_6571
  set yh : w.A.M.F := prime_power_fiber_scaling_finset_sum Finset.univ (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) ⊞₂ (2 * r) • extension_submodule_1 with hyh
  have h_le_2714 : dist ((w.invariant_approximation_element (fun k : σ × Fin N => h_arg_12325 k.1) (fun k => change_modulus (add_le_pow_add_succ k.1) (CompatibleTorsionAction k)) ⊞₂ r • extension_submodule_1) ⊞₂
      (w.invariant_approximation_element (fun k : σ × Fin N => h_arg_5085 k.1) CompatibleTorsionAction ⊞₂ r • extension_submodule_1)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := ultrascale_modulus_transfer w add_le_pow_add_succ hdvd Ω (fun α => (unit_scale_pair_approx α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(unit_scale_pair_approx α).fix X hX, (unit_scale_pair_approx α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.exists_base_coordinates_of_galois_stable_line hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) CompatibleTorsionAction h_loc_13152
    simp only [FlatUltrafilterModel.invariant_approximation_element, h_arg_6495, h_arg_1170]
    exact key
  rw [h_loc_59] at h_arg_9263 h_arg_6709 h_arg_12356
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (tot_100 + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have h_le_8647 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_le_6995) h_loc_17465) hR1) h_le_6995
  have h_loc_13236 : ((N : ℝ) * R * sc'.T) ^ tot_100 ≤ R₁ := pow_le_pow_right₀ h_le_8647 (by omega)
  have h_le_6925 : 1 ≤ R₁ := one_le_pow₀ h_le_8647
  have h_lt_109 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ h_le_6995
  have h_loc_20694 : Loc (fun ω (k : σ × Fin N) => (CompatibleTorsionAction k ω).val / Ω k.1) :=
    h_loc_13152.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have h_loc_2284 : extension_submodule_1.mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local h_loc_20694)).1
  have h_loc_3015 : (r • extension_submodule_1).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_2284, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_6995) h_loc_17465
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have h_le_363 : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have analytic_polynomial_condition_94 := com_125.FinitePrimeSets_1.product_quotient_entropy_le CompatibleTorsionAction h_loc_13152 Ω (h_le_1475 h_ne_zero_434.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos h_loc_18580 3)).ne'
  have rea_104 : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos h_loc_18580 3).le, one_le_pow₀ (n := 3) pol_110]
  have hΦ : w.WeightedFiberEstimate (r • extension_submodule_1) R₁ B₁ δ :=
    com_125.FinitePrimeSets_1.finite_observable_scale_bound w h_loc_20694 r analytic_polynomial_condition_94 hK1 h_le_363 h_loc_8439 h_loc_16434 sc.hundred_le_thirtieth_power hN1 hR1 h'T hδ hr1 rea_104 (by omega)
  have h_loc_21788 : ∀ k : σ × Fin N, siegel_uniformization_1 (CompatibleTorsionAction k) := fun k => (joint_iff_marginals_and_independence.mp h_loc_13152).1 k
  have h_loc_11422 : yh.mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    com_125.FinitePrimeSets_1.sum_smul_action_eq_zero _ _ _ (fun k => (hS k.1).2.1 (CompatibleTorsionAction k) (h_loc_21788 k)) h_loc_2284
  have h0 := block_radius_estimate w ν (h_arg_9263.mono h_loc_13236 le_rfl) (h_arg_5338.mono h_loc_13236 le_rfl) h_le_6925 h_arg_12356 h_arg_4734
    h_arg_6709 h_arg_2799 h_loc_3015 hΦ h_le_2714 h_loc_11422 h_lt_109 hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.beta_condition.le h_loc_18580.le) h1
  have h_le_5193 : 41 ≤ c := by
    have h3 : 3 ≤ tot_100 + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (tot_100 + 3) * (tot_100 + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have h_le_4125 : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [h_le_6804 α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ h_loc_18580.le (le_mul_of_one_le_left h_loc_18580.le h_le_1699) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 h_le_5193
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) h_le_6454
      _ ≤ _ := h_arg_9983 α
  obtain ⟨hprime, hsize⟩ := FinitePrimeSets_1.large_modulus_prime_estimate w Ω (fun α => dvd_trans (h_loc_3322 α) (hdvd α)) h_loc_5753
    sc.hundred_le_thirtieth_power h_le_4125 Ps hPs (h_le_1475 h_ne_zero_434.some) h_loc_16434 CompatibleTorsionAction h_loc_13152 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s valuation_weight_1 hs0 h_arg_2836 h_arg_4051
  have h_le_2937 : isi_100 yh.exists_maximal_ideal_of_valuation ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    com_125.FinitePrimeSets_1.family_energy_estimate (fun k : σ × Fin N => S k.1 (CompatibleTorsionAction k)) extension_submodule_1 r (fun k => (hS k.1).2.2.1 (CompatibleTorsionAction k) (h_loc_21788 k))
      (by rw [h_le_6571, local_value_sq_eq h_loc_20694]; exact analytic_polynomial_condition_94) (by simp [Fintype.card_prod]) hK1 h_loc_8439 h_loc_16434 sc.hundred_le_thirtieth_power rea_104 h_loc_11422
  haveI := h_ne_zero_434
  exact FinitePrimeSets_1.rat_102 sc.hundred_le_thirtieth_power h'T h_loc_17465 (Nat.ceil_lt_add_one (by positivity)).le hR1 h_arg_7552 h_loc_2635.2.2.2.1
    (hc₀ ▸ h_arg_7033) h_le_1699 (log_beta_le_scale hc1 h_loc_2635) rfl h_loc_59 hσ h_loc_8439 h_loc_16434 hε0 hr1 rea_104 hPs h_arg_4051 h0 hprime
    h_le_2937 (FinitePrimeSets_1.approximation_error_le_quarter_inv sc.hundred_le_thirtieth_power) (FinitePrimeSets_1.sum_log_primes_le_twice_sq pol_110 hPs) hsize

end com_125
