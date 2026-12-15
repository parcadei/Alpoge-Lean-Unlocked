module
public import P.GaloisNumberFieldCondition_M71675
public import P.FiniteUnionLeSum_M19182
public import P.InvariantPairApproximation_M30483
public import P.GaloisPrimeWeight_M29208
public import P.ConcatenateIntervalsBound_M60849
public import P.SevenLeScale_M02033
public import P.NonnegOfInvariantApproximation_M68529
public import P.ExistsRefinedRationalUltrascale_M17813
public import P.ApproximateTranslationWeightBound_M73080
public import P.DivLeThreeQuartersOfFourMulLe_M61013
public import P.WittMatrixEstimate_M91848
public import P.EqZeroOfDerivationRelation_M34779
public import P.ParameterConditionOfLoc_M13953

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field


theorem ArithmeticDistribution_1.log_ball_product_le {s₀ : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : FiniteMeasureScaleBounds c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.hundred_le_thirtieth_power
  have hne_106 : 0 < s₀.G := by linarith [s₀.cubic_splitting_bound]
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.lambda_le_scale_sq
  have h_mem_1528 : 0 < s₀.Y := by linarith [s₀.seven_le_scale]
  have h1 := Real.log_le_log (pow_pos (mul_pos h_ne_zero_1056 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul h_ne_zero_1056.ne' (by linarith)] at h1
  push_cast at h1
  have h_loc_3903 : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.log_scale_le
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_loc_10555 := s₀.log_scale_ratio_le
  rw [Real.log_div hne_106.ne' s₀.ramification_index_pos.ne'] at h_loc_10555
  have he1 : s₀.e ≤ 1 := le_trans s₀.linear_count_le_log_cube (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.ramification_index_pos.le he1
  rw [Real.log_mul h_ne_zero_1056.ne' hne_106.ne']
  have h_loc_6340 : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) h_loc_3903
  have h_le_2928 : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem galois_scale_parameter_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L)
    (hC : galois_measure_condition_2 L) (hR : galois_number_field_condition_4 L) (h_arg_4541 : galois_number_field_condition_6 L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.ball_scale_condition c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : PadicComplexValuation L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ exceptional_primes L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (exists_common_period_mod_ideal : κ → Tow_100 g Lp) (iA is_term_binary_apply : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1) → (∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0) →
      (∀ α, (exists_common_period_mod_ideal α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (is_term_binary_apply α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, Num_100 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (add_le_pow_add_succ : κ → ℕ) [∀ α, NeZero (add_le_pow_add_succ α)] (representation_mem_of_pair : ℕ) [NeZero representation_mem_of_pair] (z : ℝ),
      (∀ α, add_le_pow_add_succ α = w.m0 * N₀ * u α * v₁) → (∀ α, representation_mem_of_pair = add_le_pow_add_succ α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((exists_common_period_mod_ideal α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log representation_mem_of_pair ≤ z → z ≤ sc.T →
    ∀ (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc₁ 1 (add_le_pow_add_succ α) (g.ball_pair_weight (iA α) (is_term_binary_apply α)))
      (JB : ∀ α, w.InvariantPairApproximation sc σ representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))) (R ana_102 int_104 ε : ℝ),
      w.uniform_pair_approximation unit_scale_pair_approx R ana_102 ε → w.uniform_pair_approximation JB R int_104 ε → 1 ≤ R → R ^ c ≤ g.β → ana_102 ≤ sc.G → int_104 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (PadicComplexValuation L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.extension_set_of_finset < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → PadicComplexValuation L → ℝ) (valuation_weight_1 : PadicComplexValuation L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ valuation_weight_1 p) →
      (∀ p, 0 ≤ valuation_weight_1 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.log_place_weight p * ∑ α,
          ((g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).local_exponent_sum_sub_correction (top α) (s α p) p.1.P +
            ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).local_exponent_sum_sub_correction (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        ana_102 + int_104 - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.log_place_weight p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * ε * valuation_weight_1 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.extension_set_of_finset ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨tot_100, h_loc_10714⟩ := RankOneComparisonData.uniform_rank_one_comparison hC
  obtain ⟨cG, h_arg_12188⟩ := RankOneComparisonData.galois_residue_model_estimate hH hR h_arg_4541
  obtain ⟨c₁, h_arg_9134, h_arg_8007, hc₁⟩ : ∃ c₁ : ℕ, tot_100 ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨tot_100 + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := exists_refined_rational_ultrascale L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', h_ne_zero_1233⟩ := exists_refined_rational_ultrascale L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_loc_2635 hη σ q₀ p₀ hp₀ h_arg_2938 hq₀ κ _ _ hκ Lp exists_common_period_mod_ideal iA is_term_binary_apply hK h_loc_5586 h_loc_1265
    h_finite_124 h_ne_zero_900 h_arg_7329 d hi top Qs hQs N₀ u v' v₁ add_le_pow_add_succ _ representation_mem_of_pair _ z hlo_100 h_loc_18040 hu hv₁ hN₀ hz h_loc_16434 unit_scale_pair_approx JB R ana_102 int_104 ε h_loc_6093 h_loc_24806
    hR1 h_arg_7552 hDA h_loc_16078 hε0 congruent_one_pow Ps hPs s valuation_weight_1 hs h_arg_2836 h_arg_4051 a₂ ha₂ h_lt_786 htop
  have h_loc_24499 : 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have h_loc_13642 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', h_le_115⟩ := hI' w sc g (FlatUltrafilterModel.ball_scale_condition.mono w (by omega) h_loc_2635)
  obtain ⟨ultrascale, h_mem_1857⟩ := h_ne_zero_1233 w sc g (FlatUltrafilterModel.ball_scale_condition.mono w (by omega) h_loc_2635)
  have bounded_field_representation_one : ∀ s₀ : RationalUltrascale, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.log_bound_eq
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.one_le_parameter
    have h_mem_1528 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.seven_le_scale])
    have h2 := mul_le_mul_of_nonneg_right hn h_mem_1528
    linarith
  let rational_scale : RationalUltrascale := { sc' with n := 1, one_le_parameter := le_rfl, log_bound_eq := by simpa using bounded_field_representation_one sc' }
  let rational_ultrascale_2 : RationalUltrascale := { ultrascale with n := 1, one_le_parameter := le_rfl, log_bound_eq := by simpa using bounded_field_representation_one ultrascale }
  have h_le_6995 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_thirtieth_power]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ h_le_6995
  let D : RankOneComparisonData w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ add_le_pow_add_succ representation_mem_of_pair :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, log_terms_le_fractional_powers := h_loc_2635, log_bound_6 := hη, σ := σ, q₀ := q₀, p₀ := p₀, underlying_prime_eq := hp₀, ideal_factor_eq_one := h_arg_2938,
      modulus_le_two_mul_pow := hq₀, card_le := hκ, Lp := Lp, exists_common_period_mod_ideal := exists_common_period_mod_ideal, iA := iA, is_term_binary_apply := is_term_binary_apply, filtration_mono := hK, exp_eta_le_discounted_base := h_loc_5586,
      tiles := h_loc_1265, eq_one_on_interval := h_finite_124, eq_zero_of_cutoff_le := h_ne_zero_900, period_index_le := h_arg_7329, Qs := Qs, prime_power_window_spec := hQs, u := u, v' := v',
      v₁ := v₁, z := z, factor_eq_prime_prod := hlo_100, eq_mul_factor := h_loc_18040, prime_power_scale_le := hu, scale_pow_le_1 := hv₁, scale_le_prod := hN₀, card_mul_log_le := hz,
      valuation_bound_of_transcendental_ratio := h_loc_16434, unit_scale_pair_approx := unit_scale_pair_approx, JB := JB, R := R, ana_102 := ana_102, int_104 := int_104, ε := ε, analytic_set_condition := h_loc_6093, modular_set_condition_1 := h_loc_24806,
      one_le_radius := hR1, pow_le_beta := h_arg_7552, analytic_bound_le_scale := hDA, module_bound_le_scale := h_loc_16078, epsilon_nonneg := hε0, epsilon_le_one_div_hundred := congruent_one_pow, Ps := Ps,
      frobenius_at_places := hPs, s := s, valuation_weight_1 := valuation_weight_1, scale_eq_zero_or_bounded := hs, valuation_map_le_one_of_mem := h_arg_2836, weight_nonneg_2 := h_arg_4051, a₂ := a₂,
      beta_div_scale_le := ha₂, second_parameter_le_beta_mul := h_lt_786, exp_cutoff_le := htop, sc' := sc', rational_scale := rational_scale, ultrascale := ultrascale, rational_ultrascale_2 := rational_ultrascale_2,
      inner' := h_le_115, local_valuation_condition_30 := h_mem_1857, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      group_eq := rfl, loe_100 := rfl, Y₁' := rfl, dimension_eq_one := rfl, omega_eq := rfl, scale_eq_3 := rfl, exponent_eq := rfl, tau_eq := rfl,
      group_eq_1 := rfl, lower_cutoff_eq := rfl, height_eq := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      period_index_pos := Nat.ceil_pos.mpr (by linarith), eight_le_level := Nat.le_ceil _,
      period_index_le_exp := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation (κ × Fin D.N → mem_of_coordinate_extension w.D representation_mem_of_pair) ∅
  let X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair := fun i o => E o i
  have hX : siegel_uniformization_1 fun o i => X i o := hE
  obtain ⟨shi_101, shifted_entries_eq_blocks, hyA, h_le_1245, hme_110, h_mem_824, h_loc_15222, h_loc_2730⟩ := h_loc_10714 D h_arg_9134 (by omega) X hX
  obtain ⟨ŷ, Adj_101, scale_eq_1, _, Z, int_109, h_arg_1713, h_arg_3987, h_arg_5580, h_loc_16118, hS1, hS2, root_relations, h_lt_1192, hcap, hip, h_loc_6445⟩ :=
    h_arg_12188 D h_arg_8007 (by omega) h_loc_13642 X hX
  obtain ⟨B₁, B₂, h_le_7589, hB₁, h_le_1733, hB₂, hΦ₁, hΦ₂, h_mem_542⟩ := ArithmeticDistribution_1.witt_matrix_estimate D hc₁ (by omega) hX
  have h_le_1095 : (1 : ℝ) ≤ D.ultrascale.T := by linarith [D.ultrascale.hundred_le_thirtieth_power]
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := by
    obtain ⟨-, -, m₀, -, -, hm0, parabolic_automorphism_and_mul_inv, -⟩ := h_loc_2635.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have h_loc_3431 : (1 : ℝ) ≤ D.sc'.T := h_le_6995
  have log_size_le : (1 : ℝ) ≤ D.N := by exact_mod_cast D.period_index_pos
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ tot_100 with hR₁
  have h_le_6925 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le log_size_le D.one_le_radius) h_loc_3431)
  set RationalSymplecticTransport : ℝ := max R₁ (D.ultrascale.T ^ (c₁ + 110)) with hRs
  set AnalyticParametrization : ℝ := max (max (D.N * D.ana_102 + R₁) (D.N * D.int_104 + R₁)) (D.g.β * D.ultrascale.T ^ c₁) with h_arg_376
  have h_ne_zero_508 : 0 ≤ D.ana_102 := uniform_pair_approximation.nonneg_of_invariant_approximation w D.analytic_set_condition
  have h_le_1091 : 0 ≤ D.int_104 := uniform_pair_approximation.nonneg_of_invariant_approximation w D.modular_set_condition_1
  have h_le_7768 : 1 ≤ RationalSymplecticTransport := le_max_of_le_left h_le_6925
  have h_loc_7910 : ∀ j : ℕ, 0 ≤ D.ultrascale.T ^ j := fun j => pow_nonneg (by linarith) j
  have h_ne_zero_1056 : 0 ≤ D.g.β := D.g.beta_condition.le
  have h_le_8732 : RationalSymplecticTransport ≤ R₁ + D.ultrascale.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (h_loc_7910 _)) (le_add_of_nonneg_left (by linarith))
  have h_le_4388 : 0 ≤ AnalyticParametrization := le_max_of_le_right (mul_nonneg h_ne_zero_1056 (h_loc_7910 _))
  have h_le_3887 : AnalyticParametrization ≤ D.N * D.sc.G + R₁ + D.g.β * D.ultrascale.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.analytic_bound_le_scale (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.module_bound_le_scale (Nat.cast_nonneg D.N)
    have h_mem_2083 := mul_nonneg h_ne_zero_1056 (h_loc_7910 c₁)
    have hne_106 : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.hundred_le_thirtieth_power, D.sc.cubic_splitting_bound])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_loc_7204 : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.WeightedFiberEstimate x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.WeightedFiberEstimate x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.ultrascale.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.ultrascale.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_le_1095)
  have hρ : (0 : ℝ) < (⌈D.ultrascale.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have hle_124 : 0 ≤ Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_le_1095)
  have h_le_6889 : D.ultrascale.T ^ (c₁ + 110) ≤ 22 * RationalSymplecticTransport + 56 := by
    have := le_max_right R₁ (D.ultrascale.T ^ (c₁ + 110)); linarith
  have h_le_1276 : D.ultrascale.T ^ cG ≤ D.ultrascale.T ^ (c₁ + 110) := pow_le_pow_right₀ h_le_1095 (by omega)
  have h_exists_142 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * RationalSymplecticTransport + 56)
      (2 * AnalyticParametrization + 2 * B₁ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹)) ∧
      is_admissible_point S₁ ∧ dist S₁ Adj_101 ≤ (D.ultrascale.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, h_mem_842⟩ := h_lt_1192
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.type_a_weight_parity_condition.parameter_condition_of_loc hS₁.fin, h_mem_842⟩
    have h1 : D.g.β * D.ultrascale.T ^ cG ≤ AnalyticParametrization :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_1095 h_arg_8007) h_ne_zero_1056)
    have h2 : 0 ≤ 100 * (w.extension_set_of_finset : ℝ) * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hle_124
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * RationalSymplecticTransport + 56) B₂ ∧ is_admissible_point f ∧
      dist f ((⌈D.ultrascale.T ^ 10⌉₊ : ℝ).toNNReal • D.section_coordinate_condition X) ≤ (D.ultrascale.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, transformed_vector_eigenvalue⟩ := h_mem_542
    exact ⟨f, hf.mono h_le_6889 le_rfl, Ext.type_a_weight_parity_condition.parameter_condition_of_loc hf.fin, transformed_vector_eigenvalue⟩
  have h_le_7034 : w.local_divisor_weight (D.ν X) shi_101 ≤ D.N * (D.ana_102 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
      ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100 := by simpa only [sub_sub] using hme_110
  have h_loc_4872 : w.local_divisor_weight (D.ν X) shifted_entries_eq_blocks ≤ D.N * (D.int_104 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
      (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100 := by simpa only [sub_sub] using h_loc_2730
  have h_le_1964 : 0 ≤ 4 * (w.extension_set_of_finset : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.epsilon_nonneg (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have h_le_1408 : 0 ≤ (D.ultrascale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (h_loc_7910 5)) (Real.sqrt_nonneg _)
  have h_loc_9296 := D.siegel_rational_shift_estimate hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (h_mem_824.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) h_le_7034 h_loc_4872 h_le_1245 h_loc_15222
    (h_loc_7204 hΦ₁ (le_max_right _ _) le_rfl) (h_loc_7204 hΦ₂ (le_max_right _ _) le_rfl) int_109 ⟨h_arg_1713, h_arg_3987, h_arg_5580⟩ h_loc_16118
    ⟨hS1, hS2, root_relations⟩ h_exists_142 hFa hcap hip h_loc_6445 h_le_7768 h_le_4388 h_le_7589 h_le_1733 hδ hδ1 hδ hδ1 hρ h_le_1964 h_le_1408
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := ArithmeticDistribution_1.log_ball_product_le hc₁ h_le_115.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.ultrascale_error_estimate (exists_ring_maps_with_nilpotent_images := w.local_divisor_measure (D.ν X)) h_arg_9134 (by omega) h_loc_24499 rfl rfl (Nat.le_ceil _) h_le_7589 hB₁ h_le_1733 hB₂
    h_le_1408 le_rfl (com_125.Field.Quantitative_1.local_divisor_weight_nonneg _) (D.local_divisor_measure_le_1 hX) hG' (fun p hp α => D.rank_one_local_coordinate_bound hp α)
    D.sum_log_place_weight D.prime_sets_disjoint hc₁ h_le_7768 h_le_8732 h_le_4388 h_le_3887 h_loc_9296

end com_125.Field.Quantitative_1
