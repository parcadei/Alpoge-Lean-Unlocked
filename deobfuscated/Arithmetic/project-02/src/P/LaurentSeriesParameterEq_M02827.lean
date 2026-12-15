import P.ModelLiftingPrinciples_M49747

open Metric
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness

private lemma norm_sub_pow_lipschitz {s s' : ℂ} (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50)
    (j : ℕ) : ‖s ^ j - s' ^ j‖ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : ‖s' ^ j‖ ≤ (1 / 50 : ℝ) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' j
    have hsplit : s ^ (j + 1) - s' ^ (j + 1) = (s ^ j - s' ^ j) * s + s' ^ j * (s - s') := by ring
    calc ‖s ^ (j + 1) - s' ^ (j + 1)‖
        ≤ ‖s ^ j - s' ^ j‖ * ‖s‖ + ‖s' ^ j‖ * ‖s - s'‖ := by
          rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ * (1 / 50) + (1 / 50 : ℝ) ^ j * ‖s - s'‖ := by
          gcongr
      _ = 50 * (((j + 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ (j + 1)) * ‖s - s'‖ := by
          push_cast; ring

private lemma norm_sub_sum_le_twice {p : ℕ → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) {s s' A A' : ℂ}
    (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50) (hA : HasSum (fun j => p j * s ^ j) A)
    (hA' : HasSum (fun j => p j * s' ^ j) A') : ‖A - A'‖ ≤ 2 * ‖s - s'‖ := by
  have h_loc_24468 : HasSum (fun j : ℕ => 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j))
      (50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 50)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left (50 * ‖s - s'‖)
  have hle := (hA.sub hA').norm_le_of_bounded h_loc_24468 fun j => by
    rw [← mul_sub, norm_mul]
    calc ‖p j‖ * ‖s ^ j - s' ^ j‖ ≤ 1 * (50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖) :=
          mul_le_mul (hp j) (norm_sub_pow_lipschitz hs hs' j) (norm_nonneg _) zero_le_one
      _ = 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j) := by ring
  have com_102 : 50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2) = 2500 / 2401 * ‖s - s'‖ := by
    ring
  have := norm_nonneg (s - s')
  linarith

private lemma has_sum_shift {y : ℂ⸨X⸩} {k : ℕ} {t a : ℂ} (ht : t ≠ 0)
    (hy : ∀ n < -(k : ℤ), y.coeff n = 0) (h : HasSum (fun n : ℤ => y.coeff n * t ^ n) a) :
    HasSum (fun j : ℕ => y.coeff ((j : ℤ) - k) * t ^ j) (a * t ^ k) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun i j hij => by
    simpa using hij
  have house_zero_2 : ∀ n ∉ Set.range (fun j : ℕ => (j : ℤ) - k), y.coeff n * t ^ n = 0 := by
    intro n hn
    have hlt : n < -(k : ℤ) := by
      by_contra has_independent_restrictions
      exact hn ⟨(n + k).toNat, by simp only; omega⟩
    simp [hy n hlt]
  have h' := ((hinj.hasSum_iff house_zero_2).mpr h).mul_right (t ^ k)
  convert h' using 2 with j
  simp only [Function.comp_apply]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

private lemma has_sum_power_series_zero (p : ℕ → ℂ) : HasSum (fun j => p j * (0 : ℂ) ^ j) (p 0) := by
  convert hasSum_single (f := fun j => p j * (0 : ℂ) ^ j) 0 (fun j hj => by simp [hj]) using 1
  simp

theorem laurent_series_parameter_eq : laurent_sum_parameter_uniqueness := by
  intro k y z s s' a b hy hz h_loc_1835 h_mem_2367 hst
  obtain ⟨⟨h_loc_7982, hs0⟩, hya, hzb⟩ := hst s (by simp)
  obtain ⟨⟨h_arg_4991, h_ne_zero_1008⟩, h_loc_6756, h_mem_572⟩ := hst s' (by simp)
  rw [mem_ball_zero_iff] at h_loc_7982 h_arg_4991
  have hs : ‖s‖ ≤ 1 / 50 := h_loc_7982.le
  have hs' : ‖s'‖ ≤ 1 / 50 := h_arg_4991.le
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have h_ne_zero_662 : s' ≠ 0 := h_ne_zero_1008
  set P : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - k) with hP
  set Q : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - (k + 1 : ℕ)) with hQ
  have hPb : ∀ j, ‖P j‖ ≤ 1 := fun j => h_loc_1835 _
  have hQb : ∀ j, ‖Q j‖ ≤ 1 := fun j => h_mem_2367 _
  have hP0 : P 0 = 1 := by simpa [hP] using hy.1
  have h_ne_zero_368 : Q 0 = 1 := by simpa [hQ] using hz.1
  have h_mem_1290 := has_sum_shift h_ne_zero_1215 hy.2 hya
  have h_loc_242 := has_sum_shift h_ne_zero_662 hy.2 h_loc_6756
  have h_le_7113 := has_sum_shift h_ne_zero_1215 hz.2 hzb
  have h_loc_16292 := has_sum_shift h_ne_zero_662 hz.2 h_mem_572
  have h_loc_8439 : ‖(0 : ℂ)‖ ≤ 1 / 50 := by norm_num
  have mab_100 : ∀ {p : ℕ → ℂ} {u A : ℂ}, (∀ j, ‖p j‖ ≤ 1) → p 0 = 1 → ‖u‖ ≤ 1 / 50 →
      HasSum (fun j => p j * u ^ j) A → 24 / 25 ≤ ‖A‖ ∧ ‖A‖ ≤ 26 / 25 := by
    intro p u A hpb hp0 hu hA
    have h := norm_sub_sum_le_twice hpb hu h_loc_8439 hA (has_sum_power_series_zero p)
    rw [hp0, sub_zero] at h
    have h1 := norm_sub_norm_le A 1
    have h2 := norm_sub_norm_le 1 A
    rw [norm_sub_rev 1 A, norm_one] at h2
    rw [norm_one] at h1
    constructor <;> linarith
  obtain ⟨h_loc_24559, -⟩ := mab_100 hPb hP0 hs h_mem_1290
  obtain ⟨-, h_arg_5906⟩ := mab_100 hPb hP0 hs' h_loc_242
  obtain ⟨h_arg_3966, h_arg_12686⟩ := mab_100 hQb h_ne_zero_368 hs' h_loc_16292
  have h_le_7812 := norm_sub_sum_le_twice hPb hs hs' h_mem_1290 h_loc_242
  have h_loc_13288 := norm_sub_sum_le_twice hQb hs hs' h_le_7113 h_loc_16292
  have key : (s - s') * (a * s ^ k) * (b * s' ^ (k + 1)) =
      -(s' * ((a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
        a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1)))) := by
    ring
  have hnorm : ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ = ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) *
      (b * s' ^ (k + 1)) - a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ := by
    rw [← norm_mul (s - s'), ← norm_mul ((s - s') * (a * s ^ k)), key, norm_neg, norm_mul s']
  have height_linear_forms_le : ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
      a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ ≤
      1 / 50 * (2 * ‖s - s'‖ * (26 / 25) + 26 / 25 * (2 * ‖s - s'‖)) := by
    refine mul_le_mul hs' ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    rw [norm_mul (a * s ^ k - a * s' ^ k), norm_mul (a * s' ^ k)]
    gcongr
  have hlo : ‖s - s'‖ * (24 / 25) * (24 / 25) ≤ ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ := by
    gcongr
  have he := norm_nonneg (s - s')
  have house_zero_2 : ‖s - s'‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp house_zero_2)

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
