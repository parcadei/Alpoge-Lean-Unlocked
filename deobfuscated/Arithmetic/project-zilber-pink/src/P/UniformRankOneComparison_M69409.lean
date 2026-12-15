module
public import P.ApproximateTranslationWeightBound_M73080
public import P.LocalSplitCoordinates_M51206
public import P.GaloisNumberFieldCondition_M71675
public import P.IntervalEndpointDifferenceBound_M35818
public import P.SevenLeScale_M02033
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.NonnegOfInvariantApproximation_M68529

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RankOneComparisonData

open Classical in
theorem uniform_rank_one_comparison (hC : galois_measure_condition_2 L) :
    ∃ tot_100 : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), tot_100 ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair, siegel_uniformization_1 (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ tot_100
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100
    ∃ shi_101 shifted_entries_eq_blocks : w.W.M.F,
      w.IsRat shi_101 R₁ (D.N * D.ana_102 + R₁) ∧
      dist shi_101 (w.invariant_approximation_element (fun i : κ × Fin D.N => D.unit_scale_pair_approx i.1) (fun i o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o))) ≤
        4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.local_divisor_weight (D.ν X) shi_101 ≤ D.N * (D.ana_102 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
        ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat shifted_entries_eq_blocks R₁ (D.N * D.int_104 + R₁) ∧
      dist shifted_entries_eq_blocks (w.invariant_approximation_element (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.local_divisor_weight (D.ν X) shifted_entries_eq_blocks ≤ D.N * (D.int_104 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
        (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ D h_loc_19548 hc X hX R₁ m₁
  obtain ⟨h_loc_10146, hn', h_loc_22453, hY', hT', hτ', h_le_25, -, -, lie_bracket_eq_zero_of_ne, hG', h_loc_5098, h_loc_15467⟩ := D.inner'
  have h_loc_22210 : (100 : ℝ) ≤ D.sc.T := D.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ D.sc.T := by linarith only [h_loc_22210]
  have adj_101 : (0 : ℝ) < D.sc.T := by linarith only [h_loc_22210]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ pol_110 (by norm_num)
  have h_le_6995 : (1 : ℝ) ≤ D.sc'.T := le_trans pol_110 hTT'
  have hlo_132 : (0 : ℝ) < D.sc'.T := by linarith only [h_le_6995]
  have h_le_8613 : D.sc.T ^ c ≤ D.g.β := D.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ pol_110) h_le_8613
  have h_ne_zero_1056 : (0 : ℝ) < D.g.β := by linarith only [h_le_1699]
  have h_mem_2083 : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have hc1 : 1 ≤ c₁ := by omega
  have h_le_6454 : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.seven_le_scale]
  have h_mem_1528 : (0 : ℝ) ≤ D.sc.Y := by linarith only [h_le_6454]
  have hne_106 : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.cubic_splitting_bound, h_loc_22210]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.ramification_index_pos.le (one_le_pow₀ h_le_6995)) lie_bracket_eq_zero_of_ne
  have h_le_5658 : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left hne_106 (one_le_pow₀ h_le_6995)) hG'
  have h_loc_24026 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have h_loc_9836 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have hlo_156 : w.extension_set_of_finset ^ 10 ≤ D.sc.T := D.log_terms_le_fractional_powers.2.2.2
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ (by linarith only [h_loc_9836]) (by norm_num)
    linarith only [h_loc_24026, this, hlo_156]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_domain
  have h_ne_zero_753 : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have h_le_2626 : w.m0 ≠ 0 := w.radial_contraction.initial_index_pos_1.ne'
  have h_loc_1840 : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ pol_110) D.scale_pow_le_1
  have h_ne_zero_528 : D.v₁ ≠ 0 := by
    intro h; rw [h] at h_loc_1840; norm_num at h_loc_1840
  have h_loc_23152 : ∀ α, add_le_pow_add_succ α = w.m0 * D.N₀ * D.u α * D.v₁ := D.factor_eq_prime_prod
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (add_le_pow_add_succ α) (by rw [h_loc_23152 α, h]; ring)
  have h_loc_15681 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne representation_mem_of_pair (by rw [D.eq_mul_factor α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨h_le_2626⟩
  haveI : NeZero D.v₁ := ⟨h_ne_zero_528⟩
  haveI h_loc_5860 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero h_ne_zero_753 (hu0 α)⟩
  haveI h_arg_9649 : ∀ α, NeZero (D.v' α) := fun α => ⟨h_loc_15681 α⟩
  have h_loc_18792 : ∀ α, add_le_pow_add_succ α = D.Ω α * D.v₁ := fun α => by
    rw [h_loc_23152 α]; simp only [RankOneComparisonData.Ω, RankOneComparisonData.M]; ring
  have h_loc_5753 : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero h_le_2626 (mul_ne_zero h_ne_zero_753 (hu0 α)))
  have h_loc_15389 : ∀ α, (D.N₀ : ℝ) ≤ add_le_pow_add_succ α := fun α => by
    have : D.N₀ ≤ add_le_pow_add_succ α := by
      rw [h_loc_23152 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_le_2626)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h_ne_zero_528)
    exact_mod_cast this
  have h_loc_8327 : ∀ α, (add_le_pow_add_succ α : ℝ) ≤ representation_mem_of_pair := fun α => by
    have : add_le_pow_add_succ α ≤ representation_mem_of_pair := by rw [D.eq_mul_factor α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h_loc_15681 α))
    exact_mod_cast this
  have h_loc_15676 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 ?_) (pow_nonneg h_mem_1528 _)) D.scale_le_prod
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_loc_13118 : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ h_le_6454 (by have := D.sc.one_le_parameter; omega)
  have h_loc_6026 : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_2083 (by omega))
  have h_loc_1420 : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have hlo_156 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
      have abv_100 : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, h_loc_22210]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact abv_100
    linarith only [h2, h3]
  have h_ne_zero_910 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have h_loc_8422 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans h_loc_15676 hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left hlo_156 (pow_nonneg h_mem_1528 D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul h_le_25 h_loc_8422 (by positivity) (le_trans (by positivity) h_le_25)
  have hA' : ∀ α, ∃ J' : w.InvariantPairApproximation D.rational_scale 1 (add_le_pow_add_succ α) (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).concatenate_intervals, J'.Y = (D.unit_scale_pair_approx α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (D.unit_scale_pair_approx α) (sc' := D.rational_scale)
      (D.ω₁'.trans (h_loc_10146.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.loe_100.trans (h_loc_22453.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.group_eq]; exact h_le_5658) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := h_ne_zero_910 (add_le_pow_add_succ α) (h_loc_15389 α)
        have h_le_2410 : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, h_le_2410])
    obtain ⟨J₂, h_le_2898⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w J₁ (D.g.concatenate_eq_ball_pair_weight (D.tiles α).2.2).symm
    exact ⟨J₂, h_le_2898.trans hJ₁⟩
  choose h_arg_12325 h_arg_6495 using hA'
  have hB' : ∀ α, ∃ J' : w.InvariantPairApproximation D.sc' D.σ representation_mem_of_pair ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).concatenate_intervals, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (D.JB α) (sc' := D.sc') h_loc_10146 hn' h_loc_22453 hY' hTT' hee h_le_5658 hτ'
      (by rw [hY', hn']; exact h_ne_zero_910 representation_mem_of_pair (le_trans (h_loc_15389 α) (h_loc_8327 α)))
    obtain ⟨J₂, h_le_2898⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w J₁
      ((D.exists_common_period_mod_ideal α).concatenate_eq_measure_profile (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, h_le_2898.trans hJ₁⟩
  choose h_arg_5085 h_arg_1170 using hB'
  have h_loc_21939 : w.ball_scale_condition c0 D.rational_scale D.g :=
    FlatUltrafilterModel.ball_scale_condition.mono w (by omega) (FlatUltrafilterModel.ball_scale_condition.ball_scale_congr w h_loc_15467 D.ω₁' D.T₁' D.e₁' D.τ₁' D.loe_100 D.Y₁')
  have h_loc_16401 : w.ball_scale_condition c0 D.sc' D.g := FlatUltrafilterModel.ball_scale_condition.mono w (by omega) h_loc_15467
  have h_loc_22470 : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.one_le_radius (by omega)
      _ ≤ D.g.β := D.pow_le_beta
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right h_ne_zero_1056.le h_le_6995
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 h_le_6995) (by omega)
      _ ≤ D.sc'.G := h_loc_5098
  have hle_100 : D.z ≤ D.sc'.T := le_trans D.valuation_bound_of_transcendental_ratio hTT'
  have h_loc_24258 : (1 : ℝ) ≤ representation_mem_of_pair := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne representation_mem_of_pair)
  have h_loc_8439 : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_loc_24258)) D.card_mul_log_le
  have h_loc_11165 : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have h_loc_4082 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ add_le_pow_add_succ α := fun α => by
    rw [h_loc_18792 α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans h_loc_1420 D.scale_pow_le_1) (Nat.cast_nonneg _)
  have h_loc_11064 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ representation_mem_of_pair := fun α => le_trans (h_loc_4082 α) (h_loc_8327 α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.basis_card_pos.ne') (le_trans (D.frobenius_at_places p hp).2.2.1 hTT')
    · exact le_trans ((D.prime_power_window_spec _ ((mem_prime_valuation_set D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.approximate_translation_weight_bound hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.padic_prime_ideal p ≠ ⊥ ∧ D.padic_prime_ideal p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.padic_prime_ideal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, abv_100, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_6995 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_le_329 : ∀ α p, D.affine_product_remainder_le α p = 0 ∨ D.g.β / D.sc'.T ≤ D.affine_product_remainder_le α p ∧ D.affine_product_remainder_le α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have height_ratio_le : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left h_ne_zero_1056.le adj_101 hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' h_ne_zero_1056.le
    unfold RankOneComparisonData.affine_product_remainder_le
    split_ifs
    · rcases D.scale_eq_zero_or_bounded α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans height_ratio_le h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans height_ratio_le D.beta_div_scale_le, le_trans D.second_parameter_le_beta_mul hmul⟩
    · exact Or.inl rfl
  have h_le_3360 : ∀ α p, D.affine_product_remainder_le α p ≤ D.padic_complex_weight p := by
    intro α p
    unfold RankOneComparisonData.affine_product_remainder_le RankOneComparisonData.padic_complex_weight
    split_ifs
    · exact D.valuation_map_le_one_of_mem α p
    · exact le_rfl
    · exact le_rfl
  have h_le_493 : ∀ p, 0 ≤ D.padic_complex_weight p := by
    intro p
    unfold RankOneComparisonData.padic_complex_weight
    split_ifs
    · exact D.weight_nonneg_2 p
    · exact le_trans (div_nonneg h_ne_zero_1056.le adj_101.le) D.beta_div_scale_le
    · exact le_rfl
  have h_loc_17465 : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ h_le_6995 (by omega)) D.eight_le_level
  have h_loc_5238 : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ pol_110
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ pol_110 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, h_loc_22210]
    linarith only [D.period_index_le_exp, h1, h_le_8613]
  have h_le_4521 : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.card_mul_log_le
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h_loc_15681 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ representation_mem_of_pair :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (add_le_pow_add_succ α))) (D.eq_mul_factor α).symm.le
    exact_mod_cast this
  have h_loc_15518 : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [h_loc_8439]
  have h_le_7367 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (add_le_pow_add_succ α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (add_le_pow_add_succ α)) (h_loc_8327 α))
      (Nat.cast_nonneg _)) D.card_mul_log_le
  have h_le_7457 : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair ≤ D.z := fun _ => D.card_mul_log_le
  have h_loc_14160 : ∀ α, D.rational_scale.Y ^ D.rational_scale.n * (D.g.β * D.rational_scale.T) ^ c0 ≤ add_le_pow_add_succ α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul h_loc_13118 h_loc_6026 (by positivity) (pow_nonneg h_mem_1528 _)) (le_trans h_loc_15676 (h_loc_15389 α))
  have h_loc_22929 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ representation_mem_of_pair := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left h_loc_6026 (pow_nonneg h_mem_1528 _))
      (le_trans h_loc_15676 (le_trans (h_loc_15389 α) (h_loc_8327 α)))
  have hfA : ∀ α i, (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).f i ≤ D.rational_scale.n := by
    intro α i; rw [D.n₁']; simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [Tow_100.rank_one_bounds_1, Tow_100.linear_functional_bound_of_thresholds]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.exists_common_period_mod_ideal α).anti (Nat.zero_le i)) (D.period_index_le α))
    · exact Nat.zero_le _
  have h_loc_11612 : ∀ α, (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).rooted_direction_relation (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) := by
    intro α i _ _ hf
    simp only [FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.is_term_binary_apply α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.inv_sq_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_ne_zero_1056.le
    · exact absurd rfl hf
  have h_loc_12845 : ∀ α, ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).rooted_direction_relation (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [Tow_100.rank_one_bounds_1] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.inv_sq_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) h_ne_zero_1056.le
    · exact absurd rfl hf
  have hme_110 : siegel_uniformization_1 fun o (k : κ × Fin D.N) =>
      ((fun k o => reduce_coordinates (add_le_pow_add_succ k.1) (X k o)) k o, (fun k o => integral_coordinate_lift_1 (add_le_pow_add_succ k.1) (D.v' k.1) (X k o)) k o) :=
    joint_uniformization_split_lift (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (add_le_pow_add_succ := fun k : κ × Fin D.N => add_le_pow_add_succ k.1)
      (fun k => by rw [h_loc_23152 k.1]; simp only [RankOneComparisonData.M]; ring) (fun k => D.eq_mul_factor k.1) hX
  have h_loc_2730 : siegel_uniformization_1 fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : characteristic_locus) => ()) k o) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (mem_of_coordinate_extension w.D representation_mem_of_pair)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := local_divisor_spaces_support _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : κ × Fin D.N =>
      (D.affine_product_remainder_le k.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o => (Ideal.Quotient.mk (D.padic_prime_ideal p)
        (w.conjugate_integer_family 1 (fun o => reduce_coordinates (add_le_pow_add_succ k.1) (X k o)) o), optional_coordinate_row (D.Ω k.1) (reduce_coordinates (add_le_pow_add_succ k.1) (X k o)),
          integral_coordinate_lift_1 (add_le_pow_add_succ k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [RankOneComparisonData.ν, local_component_eq _ hp]
    exact congrArg _ (D.sum_reduced_coordinate_pairs hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : κ × Fin D.N =>
      (D.affine_product_remainder_le k.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o => (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family D.σ (X k) o),
        optional_coordinate_row (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [RankOneComparisonData.ν, local_component_eq _ hp]
    exact congrArg _ (D.sum_reduced_conjugates hX hp).symm
  obtain ⟨shi_101, h_arg_7929, h_arg_6709, h_arg_4625⟩ := hS w D.rational_scale D.g h_loc_21939 1 κ (by rw [D.T₁']; exact h_loc_11165)
    (fun α => D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) hfA (fun α => D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) h_loc_11612
    add_le_pow_add_succ D.z h_loc_14160 h_le_7367 (by rw [D.T₁']; exact hle_100) h_arg_12325 D.R D.ana_102 D.ε (uniform_pair_approximation.compare_pair_approximations w h_arg_6495 D.analytic_set_condition)
    D.one_le_radius (by rw [D.group_eq]; exact h_loc_22470) (by rw [D.group_eq]; exact le_trans D.analytic_bound_le_scale h_le_5658) D.epsilon_nonneg D.epsilon_le_one_div_hundred
    D.Ω h_loc_5753 (by rw [D.T₁']; exact h_loc_4082) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.padic_prime_ideal
    (by rw [D.T₁']; exact hπ') D.affine_product_remainder_le D.padic_complex_weight (by rw [D.T₁']; exact h_le_329) h_le_3360 h_le_493 D.N
    (by rw [D.T₁']; exact h_loc_17465) h_loc_5238 (fun α => w.D → ZMod (D.v' α)) h_le_4521
    (fun k o => reduce_coordinates (add_le_pow_add_succ k.1) (X k o)) (fun k o => integral_coordinate_lift_1 (add_le_pow_add_succ k.1) (D.v' k.1) (X k o)) hme_110 (D.ν X) hsupp hnA
  obtain ⟨shifted_entries_eq_blocks, h_arg_7718, h_arg_2799, h_arg_12693⟩ := hS w D.sc' D.g h_loc_16401 D.σ κ h_loc_11165
    (fun α => (D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) h_loc_12845
    (fun _ => representation_mem_of_pair) D.z h_loc_22929 h_le_7457 hle_100 h_arg_5085 D.R D.int_104 D.ε (uniform_pair_approximation.compare_pair_approximations w h_arg_1170 D.modular_set_condition_1)
    D.one_le_radius h_loc_22470 (le_trans D.module_bound_le_scale h_le_5658) D.epsilon_nonneg D.epsilon_le_one_div_hundred
    D.Ω h_loc_5753 h_loc_11064 (D.Ps ∪ D.P₂) hPs π D.padic_prime_ideal hπ' D.affine_product_remainder_le D.padic_complex_weight h_le_329 h_le_3360 h_le_493 D.N h_loc_17465 h_loc_5238
    (fun _ => Unit) h_loc_15518 X (fun _ _ => ()) h_loc_2730 (D.ν X) hsupp hnB
  have h_loc_4336 : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.period_index_pos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.one_le_radius) h_le_6995
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ h_loc_4336 (Nat.le_succ _)
  have h_loc_12726 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have h_le_50 : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans h_loc_22210 hTT') D.sc'.cubic_splitting_bound
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, h_le_50, h_le_1699]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_loc_4336 h_loc_12726) (Nat.le_succ _)
  have h_loc_15095 : w.invariant_approximation_element (fun k : κ × Fin D.N => h_arg_12325 k.1) (fun k o => reduce_coordinates (add_le_pow_add_succ k.1) (X k o)) =
      w.invariant_approximation_element (fun i : κ × Fin D.N => D.unit_scale_pair_approx i.1) (fun i o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o)) := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, h_arg_6495]
  have h_loc_3721 : w.invariant_approximation_element (fun k : κ × Fin D.N => h_arg_5085 k.1) X = w.invariant_approximation_element (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, h_arg_1170]
  rw [D.T₁'] at h_arg_7929 h_arg_6709 h_arg_4625
  rw [D.group_eq] at h_arg_4625
  rw [h_loc_15095] at h_arg_6709
  rw [h_loc_3721] at h_arg_2799
  exact ⟨shi_101, shifted_entries_eq_blocks, Ext.IsRat.mono h_arg_7929 hR₁ (add_le_add le_rfl hR₁), h_arg_6709, le_trans h_arg_4625 (add_le_add le_rfl hm₁),
    Ext.IsRat.mono h_arg_7718 hR₁ (add_le_add le_rfl hR₁), h_arg_2799, le_trans h_arg_12693 (add_le_add le_rfl hm₁)⟩

theorem rank_one_local_coordinate_bound {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
    [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {p : PadicComplexValuation L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.prime_sets_disjoint h hp
  have h_le_329 : D.affine_product_remainder_le α p = D.a₂ := by simp only [affine_product_remainder_le, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (mem_prime_valuation_set D.Qs p).1 hp
  have adj_101 : (0 : ℝ) < D.sc.T := by linarith only [D.sc.hundred_le_thirtieth_power]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.beta_condition.le adj_101.le) D.beta_div_scale_le
  rw [h_le_329]
  refine ⟨(exp_scale_increment_le D.g (D.tiles α).2.2 ((D.prime_power_window_spec _ hQ).2.2.2 α) (D.exp_cutoff_le α)).1, ?_⟩
  unfold ValuativeRankOneBounds.local_exponent_sum_sub_correction
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.inv_sq_pos.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.beta_condition.le (Real.exp_pos _).le)) ha)

end RankOneComparisonData
end com_125.Field.Quantitative_1
