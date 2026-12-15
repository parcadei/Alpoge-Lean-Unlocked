module
public import P.RankOneModulusNeZero_M25680
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace NumberFieldMeasure_11

theorem galois_ultrascale_uniform_bound (hH : galois_field_measure_condition L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.finite_ball_scale_bound cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound s.n b → g.is_ball_bound b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.InvariantPairApproximation s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ h_mem_1684 b q _ hb h_mem_1067 hle height_bound_scaled_monomial hq
  have h_loc_22210 : 100 ≤ s.T := s.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ s.T := by linarith
  have adj_101 : 0 < s.T := by linarith
  obtain ⟨⟨-, h_loc_12435, h_le_8613, hlo, -, -, -, -⟩, h_loc_22099, extension_size_le⟩ := id hW
  have h_le_1699 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le h_le_8613
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_mem_2083 : 1 < g.β * s.T := by nlinarith
  have h_loc_7584 : 0 < g.β * s.T := by linarith
  have h_loc_20596 : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
  have matrix_tuple_value : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_2001 : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699.le) _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans extension_size_le)
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_le_5005 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_loc_3603 : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left h_le_5005 exists_normalized_moment_derivative) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.exists_computable_growth_exponent P hP).2
  have hW' : w.finite_ball_scale_bound cH s g s.T := FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w hW pol_110 (by omega)
  have h_le_1486 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_loc_20596 (pow_nonneg hY _)).trans height_bound_scaled_monomial
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp tan_101).1 h_loc_3603
  obtain ⟨J⟩ := hS w β s g hW' b q hb h_mem_1067 hle h_le_1486 hq'
  have hR : s.T ^ cH ≤ s.G := matrix_tuple_value.trans (h_le_2001.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_1699.le (by omega)) matrix_tuple_value (by positivity) (by positivity)
  have lie_bracket_eq_zero_of_ne : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J hR hB lie_bracket_eq_zero_of_ne hτ lie_bracket_eq_zero_of_ne
  have h_loc_3106 : w.GeneratedFunctionAlgebra s.ω := FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w h_loc_22099
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_loc_12518⟩ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
      by_contra eva_108
      push Not at eva_108
      exact hμ (h_mem_1067.2 m μ eva_108)
    obtain ⟨h_arg_5238, h_ne_zero_748⟩ := h_loc_12518
    have hη := g.inv_sq_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_ne_zero_748
      _ ≤ g.β * s.T := by gcongr; exact e2.trans h_loc_12435
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ h_mem_2083 (by omega)
      _ ≤ s.lo := hlo
  have h_loc_11213 : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
    have h_le_8580 : 10 ≤ g.β * s.T := by nlinarith
    have hlo_156 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1056.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right h_le_8580 h_loc_7584.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul h_mem_1684 height_bound_scaled_monomial (by positivity) s.tau_pos.le
  exact ⟨{ toEquivariantApproximation := J', generated_algebra_of_ideal_bounds := h_loc_3106, concatenate_intervals := hb, le_one := hle, supp := hsupp, «hat» := h_loc_11213,
            measure_eq_1 := hq }⟩

end NumberFieldMeasure_11

namespace PlaceIntegration_2

open Classical in
theorem rank_one_measure_comparison (hH : galois_field_measure_condition L) (a : ℕ) :
    ∃ relation_idempotent_presentation : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), relation_idempotent_presentation ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : RationalUltrascale, ultrascale_condition D a s → galois_interval_comparison s s₁ →
    ∃ (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation s₁ 1 (add_le_pow_add_succ α) (D.g.ball_pair_weight (D.iA α) (D.is_term_binary_apply α)))
      (JB : ∀ α, w.InvariantPairApproximation s D.σ representation_mem_of_pair ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α)))
      (h_arg_2516 : ∀ α, w.InvariantPairApproximation s D.σ (add_le_pow_add_succ α) ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α)))
      (_ : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals)),
      (∀ α, (unit_scale_pair_approx α).Y = (D.unit_scale_pair_approx α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := NumberFieldMeasure_11.galois_ultrascale_uniform_bound hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ D h_loc_7048 hk hc s s₁ h_arg_12188 h_ne_79
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := h_arg_12188
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, h_loc_492, h_loc_480⟩ := h_ne_79
  obtain ⟨h_inj_26, h_arg_10200, ilo, iY, h_loc_19458, h_arg_7296, h_arg_13522, h_arg_8698, contract_wedge, h_arg_13762, h_arg_5626, h_arg_7712, h_arg_11558⟩ := D.local_valuation_condition_30
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have complex_structure_intertwine_map : a ≤ c₁ := by omega
  have matrix_comparison_of_local_data : k ≠ 0 := by omega
  have form_nonneg_of_mem : D.sc.n ≠ 0 := by have := D.sc.one_le_parameter; omega
  have h_loc_22210 : (100 : ℝ) ≤ D.sc.T := D.sc.hundred_le_thirtieth_power
  have adj_101 : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, h_le_8613, hle_130, -, -, -, -⟩, -, -, h_loc_15926⟩ := D.log_terms_le_fractional_powers
  have h_le_1699 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le h_le_8613
  have h_ne_zero_1056 : 0 < D.g.β := by linarith
  have h_ne_zero_507 : D.g.β ≠ 0 := h_ne_zero_1056.ne'
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (exists_normalized_moment_derivative.trans hdc) (by norm_num)).trans h_loc_15926)
  have h_mem_2083 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have h_loc_7584 : 0 < D.g.β * D.sc.T := by linarith
  have h_le_8580 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_6454 : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ h_mem_2083).trans hle_130).trans ((D.sc.exists_computable_growth_exponent P hP).1.trans (D.sc.exists_computable_growth_exponent P hP).2)
  have h_lt_528 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have h_le_1095 : 1 ≤ D.ultrascale.T := by linarith [D.ultrascale.hundred_le_thirtieth_power]
  have h_lt_1083 : 0 < D.ultrascale.T := by linarith
  have h_le_2772 : D.sc.T ≤ D.ultrascale.T := by rw [h_loc_19458]; exact le_self_pow₀ (by linarith) matrix_comparison_of_local_data
  have h_le_6285 : 1 ≤ D.g.β * D.ultrascale.T := one_le_mul_of_one_le_of_one_le h_le_1699.le h_le_1095
  have h_le_574 : D.sc.e ≤ (D.ultrascale.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.ultrascale.T ^ c₁ := one_le_pow₀ h_le_1095
    calc D.sc.e ≤ D.ultrascale.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.ramification_index_pos.le h1
      _ ≤ D.ultrascale.e := h_arg_13762
      _ = (D.ultrascale.T ^ c₁)⁻¹ := contract_wedge
      _ ≤ (D.ultrascale.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h_le_1095 complex_structure_intertwine_map)
  have h_loc_9310 : D.sc.G ≤ D.ultrascale.G := by
    have h1 : 1 ≤ D.ultrascale.T ^ c₁ := one_le_pow₀ h_le_1095
    have hne_106 : 0 ≤ D.sc.G := by linarith [D.sc.cubic_splitting_bound]
    exact (le_mul_of_one_le_left hne_106 h1).trans h_arg_5626
  have h_loc_6172 : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ add_le_pow_add_succ α ∧ add_le_pow_add_succ α ≤ representation_mem_of_pair := by
    intro α
    have hlo_100 := NeZero.ne (add_le_pow_add_succ α)
    have h_loc_18040 := NeZero.ne representation_mem_of_pair
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => hlo_100 (by rw [D.factor_eq_prime_prod α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => hlo_100 (by rw [D.factor_eq_prime_prod α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => hlo_100 (by rw [D.factor_eq_prime_prod α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => h_loc_18040 (by rw [D.eq_mul_factor α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = add_le_pow_add_succ α := by rw [D.factor_eq_prime_prod α]; simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]; ring
    · rw [D.eq_mul_factor α]; exact Nat.le_mul_of_pos_right _ hv'
  have h_le_7457 : (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair ≤ D.ultrascale.T := D.card_mul_log_le.trans (D.valuation_bound_of_transcendental_ratio.trans h_le_2772)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have h_le_3087 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have h_le_8150 : D.g.β * D.ultrascale.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [h_loc_19458, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699.le matrix_comparison_of_local_data) (pow_nonneg adj_101.le _)
  have h_le_6070 : (D.g.β * D.ultrascale.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.ultrascale.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) h_le_8150 _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h_mem_2083 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hlo_156 : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1056.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right h_le_8580 h_loc_7584.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ h_mem_2083 h_le_3087
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.scale_le_prod
  have h_loc_15676 : ∀ q : ℕ, D.N₀ ≤ q → q ≤ representation_mem_of_pair →
      D.sc.Y ^ D.sc.n * (D.g.β * D.ultrascale.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.ultrascale.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.ultrascale.T := by
    intro q h1 h2
    have tangent_size_one_of_height_axioms : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_6454) (one_le_pow₀ h_mem_2083)
    have tan_101 : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left h_le_6070 h_lt_528).trans tangent_size_one_of_height_axioms, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_156 (inv_nonneg.2 h_ne_zero_1056.le)) h_lt_528
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.ultrascale.τ * q := mul_le_mul h_arg_13522 tangent_size_one_of_height_axioms (by linarith) D.ultrascale.tau_pos.le
    · have h_loc_18040 : (q : ℝ) ≤ representation_mem_of_pair := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log tan_101 h_loc_18040) (by linarith)).trans h_le_7457
  have h_loc_11637 := fun α : κ => h_loc_15676 (add_le_pow_add_succ α) ((h_loc_6172 α).1.trans (h_loc_6172 α).2.1) (h_loc_6172 α).2.2
  have h_loc_3948 := fun α : κ => h_loc_15676 (D.M α) (h_loc_6172 α).1 ((h_loc_6172 α).2.1.trans (h_loc_6172 α).2.2)
  have h_loc_4965 := fun α : κ => h_loc_15676 representation_mem_of_pair ((h_loc_6172 α).1.trans ((h_loc_6172 α).2.1.trans (h_loc_6172 α).2.2)) le_rfl
  have hme_112 : ∀ α, ∃ J' : w.InvariantPairApproximation s₁ 1 (add_le_pow_add_succ α) (D.g.ball_pair_weight (D.iA α) (D.is_term_binary_apply α)), J'.Y = (D.unit_scale_pair_approx α).Y := by
    intro α
    refine FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (D.unit_scale_pair_approx α) (by rw [hω₁, hω, h_inj_26, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [h_loc_492, hlo, ilo, D.lo₁]) (by rw [h_loc_480, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact h_le_2772)
      (by rw [D.e₁, he₁, he]; exact h_le_574) (by rw [D.G₁, hG₁, hG]; exact h_loc_9310)
      (by rw [hτ₁, hτ, D.τ₁]; exact h_arg_7296) ?_
    rw [h_loc_480, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_6454 form_nonneg_of_mem) (by positivity)).trans (h_loc_11637 α).2.1
  have hJB : ∀ α, ∃ J' : w.InvariantPairApproximation s D.σ representation_mem_of_pair ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (D.JB α) (by rw [hω, h_inj_26]) (by rw [hn, h_arg_10200]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact h_le_2772) (by rw [he]; exact h_le_574) (by rw [hG]; exact h_loc_9310)
      (by rw [hτ]; exact h_arg_7296) ?_
    rw [hY, iY, hn, h_arg_10200, hτ]
    exact (h_loc_4965 α).2.1
  choose unit_scale_pair_approx hme_112 using hme_112
  choose JB hJB using hJB
  have hWs : w.finite_ball_scale_bound cF s D.g s.T := by
    obtain ⟨-, h_arg_2769⟩ := h_arg_11558
    have h := FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w h_arg_2769 h_le_1095 hcF
    simpa only [FlatUltrafilterModel.finite_ball_scale_bound, AdmissibleScale, hω, hlo, hY, hT] using h
  have h_le_3485 : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ h_le_6285 hcF).trans h_arg_7712
  have uniform_points_of_dehomogenization : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have h_mem_2368 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact h_arg_8698.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h_le_1095 ha4))
  have h_le_3394 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact h_arg_13522
  have h_loc_21171 : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have h_loc_3259 : ∀ α, Nonempty (w.InvariantPairApproximation s D.σ (add_le_pow_add_succ α) ((D.exists_common_period_mod_ideal α).measure_profile (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs h_le_3485 uniform_points_of_dehomogenization h_mem_2368 h_le_3394 _ (add_le_pow_add_succ α) (by rw [hn, h_arg_10200]; exact (D.JB α).concatenate_intervals) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, h_arg_10200, hT]; exact (h_loc_11637 α).1) (by rw [hT]; exact (h_loc_11637 α).2.2)
    rw [← com_125.Tow_100.concatenate_eq_measure_profile (D.exists_common_period_mod_ideal α) (h_loc_21171 α)]
    exact com_125.ValuativeRankOneBounds.interval_condition_of_affine_relation _
  have h_loc_36 : ∀ α τ', Nonempty (w.InvariantPairApproximation s τ' (D.M α)
      ((conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals)) := by
    intro α τ'
    have h_loc_16055 : ∀ i, (D.exists_common_period_mod_ideal α).linear_functional_bound_of_thresholds i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.exists_common_period_mod_ideal α).anti (Nat.zero_le i)).trans (D.period_index_le α))
    have hf : ∀ i, (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, h_arg_10200]
      have := h_loc_16055 i
      simp only [conjugate_bound_family, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, Tow_100.rank_one_bounds_1]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs h_le_3485 uniform_points_of_dehomogenization h_mem_2368 h_le_3394 _ (D.M α) (com_125.ValuativeRankOneBounds.concatenate_intervals_bound_1 _ hf)
      (com_125.ValuativeRankOneBounds.interval_condition_of_affine_relation _) (com_125.ValuativeRankOneBounds.concatenate_intervals_le_one _)
      (by rw [hY, iY, hn, h_arg_10200, hT]; exact (h_loc_3948 α).1) (by rw [hT]; exact (h_loc_3948 α).2.2)
  exact ⟨unit_scale_pair_approx, JB, fun α => (h_loc_3259 α).some, fun α τ' => (h_loc_36 α τ').some, hme_112, hJB⟩

end PlaceIntegration_2
end com_125.Field.Quantitative_1
