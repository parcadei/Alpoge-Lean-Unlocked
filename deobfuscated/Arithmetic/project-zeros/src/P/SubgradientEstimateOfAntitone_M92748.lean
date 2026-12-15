module
public import P.ConfigurationMapNormalization_M98452
public import P.FinsetSumMemCone_M52545
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantMatrixBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

theorem subgradient_estimate_of_antitone {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hd : d ≤ G) (nonvanishing_on_closed_ball_of_frequently : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with h_arg_5284
  have hM : 10 ^ 4 ≤ M := by rw [h_arg_5284, le_div_iff₀ he0]; nlinarith
  have h_loc_3028 : G = M * e := by rw [h_arg_5284, div_mul_cancel₀ _ he0.ne']
  have first_period_eq : 0 ≤ M := by linarith
  have h_le_1159 : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hne_106 : 0 < G := by linarith
  have h_le_6151 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nonvanishing_on_closed_ball_of_frequently (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right h_le_6151 he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum has_matrix_derivative_at_ratio
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [h_loc_3028]; ring
    have h_lt_1240 : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem cone_smul (w₀ : com_125.FlatUltrafilterModel) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (κ : ℝ≥0)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) : w₀.con_100 P n (κ • a) E = κ • w₀.con_100 P n a E := by
  unfold com_125.FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [com_125.Cone.sum_filtration_increments_smul (w₀.sys P h7) ha κ hE, Core.map_nnreal_smul]
  · exact (MetricCone.smul_zero_1 κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem uniform_prime_power_weight (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (P : Nat.Primes) {n : ℕ} {a : ExtendedRiemannHypothesis_1.galois_weight_type L}
    (ha : ∀ τ, nonnegative_function_family_bound n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o i => E i o) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n ((κ • a) p.2) (E p)) =
      κ • prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [com_125.smul_finset_sum_character]
  refine congrArg _ (funext fun p => ?_)
  exact cone_smul w.exists_derivation_over_algebraic_extension P (ha p.2) κ (siegel_uniformization_coordinate_3 (q := fun _ => (P : ℕ) ^ n) hE p)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantMatrixBounds
