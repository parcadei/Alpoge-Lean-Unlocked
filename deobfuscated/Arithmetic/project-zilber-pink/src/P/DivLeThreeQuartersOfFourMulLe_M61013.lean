module
public import P.SiegelRationalShiftEstimate_M62768
public import P.UniformRankOneComparison_M69409
public import P.NonnegOfInvariantApproximation_M68529
public import P.UniformBoundOfParameterBounds_M40604
public import P.WeightedFinsetScaleEstimate_M71657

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

theorem div_le_three_quarters_of_four_mul_le {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have h_loc_24386 : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ h_loc_24386 (by positivity)]
  nlinarith

theorem four_mul_le_pow_of_three_le {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem twice_sq_le_pow {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem linear_bound_of_product_bound {c tot_100 k c₁ : ℕ} (hc : 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (tot_100 + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem log_prod_primes_le_sq {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace RankOneComparisonData
variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair)

set_option maxHeartbeats 800000 in
open Classical in
theorem ultrascale_error_estimate {tot_100 : ℕ} (h_loc_19548 : tot_100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {exists_ring_maps_with_nilpotent_images B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.ultrascale.T ^ 20)⁻¹) (hκ' : κ' = (D.ultrascale.T ^ 20)⁻¹)
    (hρ : D.ultrascale.T ^ 10 ≤ ρ) (h_le_7589 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.ultrascale.T) ^ (c₁ + 2)) (h_le_1733 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.ultrascale.T) ^ (c₁ + 2)) (h_le_1408 : 0 ≤ E₀)
    (h_loc_16118 : E₀ ≤ (D.ultrascale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (h_ne_zero_1158 : 0 ≤ exists_ring_maps_with_nilpotent_images)
    (hlo_166 : exists_ring_maps_with_nilpotent_images ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * (min (D.padic_complex_weight p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (h_arg_14343 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.log_place_weight p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {RationalSymplecticTransport AnalyticParametrization : ℝ}
    (h_le_7768 : 1 ≤ RationalSymplecticTransport) (hRs : RationalSymplecticTransport ≤ (D.N * D.R * D.sc'.T) ^ tot_100 + D.ultrascale.T ^ (c₁ + 110)) (h_le_4388 : 0 ≤ AnalyticParametrization)
    (hBs : AnalyticParametrization ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ tot_100 + D.g.β * D.ultrascale.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100
    let E := 4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * RationalSymplecticTransport + 56
    let B' := 2 * AnalyticParametrization + 2 * B₁ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)
    let h_loc_4972 : PadicComplexValuation L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z
    0 ≤ (D.N * (D.ana_102 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
          ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (top α) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - h_loc_4972 p)) + m₁) +
        (D.N * (D.int_104 - ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ α,
          (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (hi α) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - h_loc_4972 p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / δ) + 30 * δ * exists_ring_maps_with_nilpotent_images +
        ∑ p ∈ D.Ps, w.log_place_weight p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T) +
        ∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * (Fintype.card κ * D.N / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ))) +
        100 * w.extension_set_of_finset ^ 3 * R' * Real.log (100 * w.extension_set_of_finset * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.extension_set_of_finset * (2 * E + 30 * δ + E₀ + κ') * exists_ring_maps_with_nilpotent_images →
    ∑ p ∈ D.Ps, w.log_place_weight p * ∑ α,
        ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (top α) (D.s α p) p.1.P +
          ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.ana_102 + D.int_104 - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.log_place_weight p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, h_le_5658, h_mem_1191, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.local_valuation_condition_30
  obtain ⟨⟨-, ⟨-, -, h_mem_2083, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, h_lt_1085⟩⟩ := D.log_terms_le_fractional_powers
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have polynomial_relation_iff : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.modulus_le_two_mul_pow
  have pol_110 : (1 : ℝ) ≤ D.sc.T := by linarith
  have adj_101 : (0 : ℝ) < D.sc.T := by linarith
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have h_le_626 : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 2 := by nlinarith only [h_ne_85]
  have h_le_1699 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ pol_110).trans h_mem_2083
  have h_ne_zero_1056 : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.period_index_pos
  have lie_103 : (0 : ℝ) < (D.N : ℝ) := by linarith
  have h_le_8537 : 4 ≤ k := by omega
  have h_le_6995 : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ pol_110
  have h_le_8645 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact four_mul_le_pow_of_three_le polynomial_relation_iff (by norm_num)
  have h_le_3019 : 4 * D.sc.T ≤ D.ultrascale.T := by rw [hT'']; exact four_mul_le_pow_of_three_le polynomial_relation_iff (by omega)
  have h_le_3755 : 4 * D.sc.T ≤ D.sc.T ^ 3 := four_mul_le_pow_of_three_le polynomial_relation_iff (by norm_num)
  have h_lt_1083 : 0 < D.ultrascale.T := by linarith
  have hlo_132 : 0 < D.sc'.T := by linarith
  have h_le_2222 : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_3250 : 2 * D.sc.T ^ 2 ≤ D.ultrascale.T := by rw [hT'']; exact twice_sq_le_pow polynomial_relation_iff h_le_8537
  have h_loc_8439 : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (representation_mem_of_pair : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne representation_mem_of_pair)
    have := D.card_mul_log_le
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.log_place_weight p := fun p => by
    unfold Ext.log_place_weight
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have h_le_8030 : 0 ≤ D.a₂ := le_trans (div_nonneg h_ne_zero_1056.le adj_101.le) D.beta_div_scale_le
  have h_le_493 : ∀ p, 0 ≤ D.padic_complex_weight p := fun p => by
    unfold RankOneComparisonData.padic_complex_weight
    split_ifs
    · exact D.weight_nonneg_2 p
    · exact h_le_8030
    · exact le_rfl
  have h_ne_zero_180 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := log_prod_primes_le_sq pol_110 fun Q hQ => (D.prime_power_window_spec Q hQ).2.2.1
  have h_ne_zero_58 : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have h_loc_22287 : ∑ p ∈ D.P₂, w.log_place_weight p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h_loc_8506 | h_lt_659
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp h_loc_8506
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, h_loc_8506, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [uniform_pair_approximation.nonneg_of_invariant_approximation w D.analytic_set_condition, uniform_pair_approximation.nonneg_of_invariant_approximation w D.modular_set_condition_1]
  have h_loc_8281 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast h_lt_659
  have h_loc_15779 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have h_le_6531 : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 h_le_6995)).trans h_mem_1191
  have hlo_167 : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ h_le_6995
      nlinarith only [h, h1, h_le_5658]
  have h_le_6503 : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.period_index_le_exp
  have h_le_7583 : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have h_le_8074 : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have h_le_4133 : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have h_le_4791 : RationalSymplecticTransport ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ tot_100 + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have h_loc_5615 : AnalyticParametrization ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ tot_100 + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left hlo_167 lie_103.le
    rw [← hT', ← hT'']
    linarith
  have hM := LogarithmicComparison.log_covering_bound polynomial_relation_iff h_ne_85 h_lt_1085 h_mem_2083 D.one_le_radius D.pow_le_beta hN1 h_le_6503 h_le_6531 h_le_7583 h_loc_19548 hk hc
    hc₁ h_le_7589 h_le_8074 h_le_1733 h_le_4133 h_le_7768 h_le_4791 h_le_4388 h_loc_5615
  rw [← hT'', ← hT'] at hM
  rw [hT''] at h_loc_16118
  have h_loc_15221 := FinitePowerBounds.weighted_finset_scale_estimate (D.Ps ∪ D.P₂) w.log_place_weight D.padic_complex_weight polynomial_relation_iff h_ne_85 h_lt_1085 h_ne_zero_1056.le h_le_8537 hN1 h_loc_8281 h_loc_8439
    D.valuation_bound_of_transcendental_ratio D.epsilon_nonneg (fun p _ => hwt p) (fun p _ => h_le_493 p) h_le_1408 h_loc_16118 h_ne_zero_1158 hlo_166
  rw [← hT'', ← hT', Finset.sum_union hdisj] at h_loc_15221
  have h_mem_805 : ∀ p ∈ D.P₂, D.padic_complex_weight p = D.a₂ := fun p hp => by
    simp [RankOneComparisonData.padic_complex_weight, hp, Finset.disjoint_right.mp hdisj hp]
  have h_mem_2167 : ∀ p ∈ D.P₂, ∀ α, D.affine_product_remainder_le α p = D.a₂ := fun p hp α => by
    simp [RankOneComparisonData.affine_product_remainder_le, hp, Finset.disjoint_right.mp hdisj hp]
  have h_mem_623 : (∑ p ∈ D.P₂, w.log_place_weight p * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← h_loc_22287, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [h_mem_805 p hp]
  have h_le_4957 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) := by
    rw [← h_loc_22287, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_mem_805 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_arg_14343 p hp α).1]
  have h_loc_7348 : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) := by
    rw [← h_loc_22287, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [h_mem_805 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_arg_14343 p hp α).2]
  have h_loc_24001 := mul_le_mul_of_nonneg_left h_le_4957 lie_103.le
  have h_loc_24389 := mul_le_mul_of_nonneg_left h_loc_7348 lie_103.le
  have h_mem_268 : (∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, h_loc_22287]
    have h_lt_505 : 0 < ρ := lt_of_lt_of_le (pow_pos h_lt_1083 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_3250
    have hX2 : D.ultrascale.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_le_6701 : D.sc.T ^ 2 ≤ D.ultrascale.T := by linarith only [h_le_3250, sq_nonneg D.sc.T]
      have h_loc_102 := mul_le_mul_of_nonneg_left h_le_6701 (pow_pos h_lt_1083 9).le
      have e : D.ultrascale.T ^ 9 * D.ultrascale.T = D.ultrascale.T ^ 10 := by ring
      linarith only [h_loc_102, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le h_loc_8281 hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul h_ne_zero_180 (mul_le_mul_of_nonneg_left hY h_le_8030) (mul_nonneg h_le_8030 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, h_le_8030]
  have filtered_interpolant : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (h_ne_zero_180.trans h_le_2222) (div_nonneg h_ne_zero_1056.le hlo_132.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ pol_110 (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (h_ne_zero_180.trans this) (div_nonneg h_ne_zero_1056.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.epsilon_nonneg
      positivity
    have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right h_le_626 hQ
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left f1 h_loc_15779
    have bracket_eq_zero_of_fixed := mul_le_mul_of_nonneg_left f2 h_loc_15779
    have bracket_map_of_fixed_vector : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right h_loc_8281 h_ne_zero_1056.le
      linarith only [this]
    have trace_matrix_mul_vec_eq_zero : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg h_loc_15779 h_ne_zero_1056.le
    have measure_bound_at_eight : 0 ≤ w.extension_set_of_finset ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight]
  have h_loc_10540 := mul_le_mul_of_nonneg_left filtered_interpolant lie_103.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have h_le_329 : ∀ α, D.affine_product_remainder_le α p = D.s α p := fun α => by simp [RankOneComparisonData.affine_product_remainder_le, hp]
    have h_mem_1607 : D.padic_complex_weight p = D.valuation_weight_1 p := by simp [RankOneComparisonData.padic_complex_weight, hp]
    simp only [h_le_329, h_mem_1607]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have h_lt_138 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.ultrascale.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := div_le_three_quarters_of_four_mul_le h_ne_zero_1056.le adj_101 h_le_8645
      have a2 := div_le_three_quarters_of_four_mul_le h_ne_zero_1056.le adj_101 h_le_3755
      have a3 := div_le_three_quarters_of_four_mul_le h_ne_zero_1056.le adj_101 h_le_3019
      linarith
    have h_le_3146 : 2 * (400 * w.extension_set_of_finset * D.ε * D.valuation_weight_1 p * Real.sqrt D.z) + 80 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z ≤
        10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.valuation_weight_1 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.epsilon_nonneg (D.weight_nonneg_2 p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right h_le_626 hQ
      have h2 : 0 ≤ w.extension_set_of_finset ^ 2 * (D.ε * D.valuation_weight_1 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.ultrascale.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have h_loc_8110 : 200 * k ≤ c := linear_bound_of_product_bound hc
      have h_loc_8543 : (200 : ℝ) * k ≤ c := by exact_mod_cast h_loc_8110
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg h_le_1699
      have h_loc_4601 : 0 ≤ Real.log D.sc.T := Real.log_nonneg pol_110
      have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul h_ne_zero_1056.ne' (by positivity), Real.log_pow, Real.log_mul h_ne_zero_1056.ne' adj_101.ne']
      nlinarith only [h_loc_8543, hlb, h_loc_4601, val_151]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.valuation_weight_1 p * Real.sqrt D.z) + (80 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.ultrascale.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have h_le_2403 : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_ne_zero_1056.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.ultrascale.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL h_le_2403
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) lie_103.le
    have h_le_5552 : D.g.β / D.ultrascale.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.ultrascale.T)) := by
      have h_loc_23187 : 0 ≤ D.g.β / D.ultrascale.T := div_nonneg h_ne_zero_1056.le h_lt_1083.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 h_loc_8281
      nlinarith only [this, h_loc_23187]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, h_le_5552]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.log_place_weight p * ((D.N : ℝ) * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.log_place_weight p * ((D.N : ℝ) * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro h_loc_9296
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h_loc_9296
  have h_le_1741 : 0 ≤ ((D.N : ℝ) * (D.ana_102 - ((∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100) +
        ((D.N : ℝ) * (D.int_104 - ((∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100) +
        2 * B₁ + B₂ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) + 30 * (D.ultrascale.T ^ 20)⁻¹ * exists_ring_maps_with_nilpotent_images +
        (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T)) + (∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ)))) +
        100 * w.extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log (100 * w.extension_set_of_finset * (22 * RationalSymplecticTransport + 56) * (2 * AnalyticParametrization + 2 * B₁ +
          100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) + B₂ + 3) / (D.ultrascale.T ^ 20)⁻¹) ^ 2 +
        10 * w.extension_set_of_finset * (2 * (4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.ultrascale.T ^ 20)⁻¹ + E₀ + (D.ultrascale.T ^ 20)⁻¹) * exists_ring_maps_with_nilpotent_images := h_loc_9296
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100 + 2 * B₁ + B₂ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) +
      100 * w.extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log (100 * w.extension_set_of_finset * (22 * RationalSymplecticTransport + 56) * (2 * AnalyticParametrization + 2 * B₁ +
          100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) + B₂ + 3) / (D.ultrascale.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have h_loc_18917 : 30 * (D.ultrascale.T ^ 20)⁻¹ * exists_ring_maps_with_nilpotent_images + 10 * w.extension_set_of_finset * (2 * (4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.ultrascale.T ^ 20)⁻¹ + E₀ + (D.ultrascale.T ^ 20)⁻¹) * exists_ring_maps_with_nilpotent_images ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.log_place_weight p * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.log_place_weight p * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := h_loc_15221
  have rational_function_derivation_identity : (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * ((Fintype.card κ : ℝ) * (80 * w.extension_set_of_finset ^ 2 * D.ε * D.padic_complex_weight p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have rat_func_derivation_identity : (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.ana_102 + (D.N : ℝ) * D.int_104 -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ tot_100 + 2 * B₁ + B₂ + 100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) +
      100 * w.extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log (100 * w.extension_set_of_finset * (22 * RationalSymplecticTransport + 56) * (2 * AnalyticParametrization + 2 * B₁ +
          100 * w.extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / (D.ultrascale.T ^ 20)⁻¹) + B₂ + 3) / (D.ultrascale.T ^ 20)⁻¹) ^ 2) + (30 * (D.ultrascale.T ^ 20)⁻¹ * exists_ring_maps_with_nilpotent_images + 10 * w.extension_set_of_finset * (2 * (4 * w.extension_set_of_finset * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.ultrascale.T ^ 20)⁻¹ + E₀ + (D.ultrascale.T ^ 20)⁻¹) * exists_ring_maps_with_nilpotent_images) + (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.ultrascale.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.ultrascale.T)) + (∑ p ∈ D.P₂, w.log_place_weight p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.ultrascale.T + D.ultrascale.T ^ 9 / (2 * ρ)))) := by
    linarith only [h_le_1741]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.log_place_weight p * (∑ α, (((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.affine_product_remainder_le α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.padic_complex_weight p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.extension_set_of_finset * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [h_loc_24001, h_loc_24389]
  refine le_of_mul_le_mul_left ?_ lie_103
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, ((D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)).local_exponent_sum_sub_correction (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.ana_102 + D.int_104 - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.is_term_binary_apply α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.log_place_weight p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.valuation_weight_1 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.extension_set_of_finset ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [h_mem_623] at h_loc_18917
  linarith only [rat_func_derivation_identity, step3, hM', h_loc_18917, h_mem_268, h_loc_10540, rational_function_derivation_identity]

end RankOneComparisonData
end com_125.Field.Quantitative_1
