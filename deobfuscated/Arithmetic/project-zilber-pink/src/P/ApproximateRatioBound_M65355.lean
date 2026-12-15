module
public import P.UltrafilterGaloisBounds_M67883

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_scale_bound.app_100 {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (continuous_matrix_eq : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hne_106 : (0 : ℝ) ≤ G := by linarith
  have h_mem_1528 : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ hne_106 hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ hne_106 hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg h_mem_1528 (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) h_mem_1528
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg hne_106 j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) h_mem_1528
      _ ≤ q := hq
  have h_loc_22259 : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg h_mem_1528 (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB h_loc_22259
    _ ≤ q := hE

theorem rank_one_family_scale_bound (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : local_coordinate_family κ Ps sc.n, ball_index_weight (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ ball_index_weight (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (ball_index_weight (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ Θ _ _ X V Ps s hH exh_100
  obtain ⟨⟨-, ⟨-, -, h_loc_22088, -⟩⟩, -⟩ := hH.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  have h_loc_17789 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
  have submodule_independence : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    linarith
  have h_loc_13118 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have h_le_4187 : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
  have key : ∀ γ : local_coordinate_family κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (ball_index_weight (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, ball_index_weight (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((scale_discretization_index (place_index p.1) (ball_scale_1 g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', scale_discretization_index (place_index p.1) (ball_scale_1 g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ place_index p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, h_le_7061, -⟩ := hH.finite_place_sum_bound p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (place_index p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ place_index p.1)
      have h_loc_23183 : (place_index p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) h_le_7061
      have hX : ball_scale_1 g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < ball_scale_1 g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨h_arg_8953, h_arg_2076, -⟩ := discretization_index_spec hP2 hX1
      have continuous_matrix_eq : (1 : ℝ) ≤ (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) := by linarith
      have integral_extension_eq : (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ≤ (place_index p.1 : ℝ) * ball_scale_1 g sc.T := h_arg_2076.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (h_loc_23183.trans h_loc_17789) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := discretization_power_mul_le (place_index p.1) (ball_scale_1 g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (scale_index (place_index p.1) (ball_scale_1 g sc.T) sc.n : ℝ) =
          (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [scale_index, Nat.cast_pow]
      rw [hs] at hb2
      have hk := rational_scale_bound.app_100 (e := 30 * cF) (c := c) submodule_independence h_loc_13118 continuous_matrix_eq integral_extension_eq (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have h_le_4151 : (0 : ℝ) < (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) h_le_4151, a, ?_⟩
      have h_lt_1355 : 0 < discretization_index (place_index p.1) (ball_scale_1 g sc.T) := by
        have h0 : (0 : ℝ) < (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos h_lt_1355 _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le h_loc_13118 (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < ball_index_weight (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left h_le_4187 (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (ball_index_weight (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := exh_100 a

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5
