module
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.LogQuadraticBound_M64423
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Line
variable {K : Type} [Field K]

theorem eq_of_ratio_coordinates {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (weighted_atlas_transform.field_range_le_of_ratios_generate x).1 + b * (weighted_atlas_transform.field_range_le_of_ratios_generate x).2 = 0) (hy : a * (weighted_atlas_transform.field_range_le_of_ratios_generate y).1 + b * (weighted_atlas_transform.field_range_le_of_ratios_generate y).2 = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      simp [weighted_atlas_transform.field_range_le_of_ratios_generate] at hx hy
      rcases hab with h | h
      · exact h hx
      · exact h (by simpa [hx] using hy)
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      simp [weighted_atlas_transform.field_range_le_of_ratios_generate] at hx hy
      rcases hab with h | h
      · exact h hy
      · exact h (by simpa [hy] using hx)
    | coe w =>
      simp [weighted_atlas_transform.field_range_le_of_ratios_generate] at hx hy
      have ha : a ≠ 0 := by
        rintro rfl
        rcases hab with h | h
        · exact h rfl
        · exact h (by simpa using hx)
      have hm : a * (u - w) = 0 := by linear_combination hx - hy
      have huw := (mul_eq_zero.1 hm).resolve_left ha
      rw [sub_eq_zero] at huw
      rw [huw]

theorem exists_proportional_pair {s : OnePoint K} {q₁ q₂ : K} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (h : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * q₂ = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * q₁) : ∃ c : K, c ≠ 0 ∧ weighted_atlas_transform.field_range_le_of_ratios_generate s = c • (q₁, q₂) := by
  induction s using OnePoint.rec with
  | infty =>
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate] at h
    have h1 : q₁ ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd h hq
    refine ⟨q₁⁻¹, inv_ne_zero h1, ?_⟩
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate, h, h1]
  | coe u =>
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate] at h
    have h2 : q₂ ≠ 0 := by
      intro h2
      rcases hq with hq | hq
      · exact hq (by rw [← h, h2, mul_zero])
      · exact hq h2
    refine ⟨q₂⁻¹, inv_ne_zero h2, ?_⟩
    simp only [weighted_atlas_transform.field_range_le_of_ratios_generate, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul]
    ext
    · simp only
      rw [← h]
      field_simp
    · simp only
      field_simp

theorem fiber_invariant_smul [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (q : K × K) {c : K} (hc : c ≠ 0) :
    D.exi_107.exi_113 (c • q) = D.exi_107.exi_113 q := by
  apply Mri_100.ext
  funext a
  simp only [weighted_atlas_transform.FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact weighted_atlas_transform.SaturatedSiegelFamilyData.polynomial_criterion_smul _ q hc

theorem fiber_invariant_eq [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {q : K × K} (hq : D.uniform_polynomial_criterion q) :
    D.exi_107.exi_113 q = D.exi_113 q := by
  apply Mri_100.ext
  funext a
  simp only [weighted_atlas_transform.FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1, D.step_eq_map_binary_monomial hq]
  exact D.fiber_eq_map_binary_monomial _ hq

end Line

theorem scale_quotient_le_delta {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S * (S + 6000 * S ^ 3)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have h_le_3474 : (10 : ℝ) ^ 24 ≤ S ^ 12 := by
    calc (10 : ℝ) ^ 24 = 100 ^ 12 := by norm_num
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
  have h_le_1512 : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hrX : 16 * r * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by
    rcases le_or_gt X 0 with h_loc_24386 | h_loc_24386
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by nlinarith
      linarith
  have exists_mvpolynomial_of_bivariate : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ S ^ 17 := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
    have h5 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ 192032 * S ^ 5 := by nlinarith [pow_pos hS0 3, pow_pos hS0 5]
    have abv_100 : 192032 * S ^ 5 ≤ S ^ 12 * S ^ 5 := by nlinarith [pow_pos hS0 5]
    calc _ ≤ 192032 * S ^ 5 := h5
      _ ≤ S ^ 12 * S ^ 5 := abv_100
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end com_125
