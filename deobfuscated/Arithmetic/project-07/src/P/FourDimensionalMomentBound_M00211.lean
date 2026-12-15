module
public import P.TorusFourierSum_M54818

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
open UnitAddTorus MeasureTheory w_arith.PolynomialMeasure_10.admissible_support_index

namespace torus_measure_condition

theorem coefficient_norm_one_eq_box_card (d n : ℕ) : lattice_coefficient_functional d n (fun _ => 1) = (integer_box d n).card := by
  simp [lattice_coefficient_functional]

theorem integer_box_card_sq_le {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : real_function_bound_condition K)
    (hS : fourth_moment_count_bound) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((integer_box 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [coefficient_norm_one_eq_box_card] at h2
  set N : ℝ := ((integer_box 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * lattice_weight_sum 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem fourth_moment_bound_dimension_four {K : ℝ → ℝ} (hE : real_function_bound_condition K) (h4 : torus_fourier_condition) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖torus_fourier_sum 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2 := by
  have h : (fun t => ‖torus_fourier_sum 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖torus_fourier_sum 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖torus_fourier_sum 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem four_dimensional_moment_bound {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : real_function_bound_condition K)
    (hS : fourth_moment_count_bound) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((integer_box 4 n).card : ℝ) * lattice_coefficient_functional 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        lattice_coefficient_functional 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (integer_box 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ lattice_coefficient_functional 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((integer_box 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((integer_box 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((integer_box 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (integer_box_card_sq_le hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end torus_measure_condition

open torus_measure_condition in
theorem torus_measure_of_fourier_bounds (h4 : torus_fourier_condition) (hS : fourth_moment_count_bound) (hP : torus_fourier_condition_1) : torus_measure_condition := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (integer_box 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ lattice_coefficient_functional 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_loc_19339 := hK ε hε
  have blo_104 : 0 ≤ K ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg h_loc_19339 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have h_loc_20833 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have h_loc_13243 : lattice_coefficient_functional 4 n a ^ ((p - 4) / 2) * lattice_coefficient_functional 4 n a ^ 2 = lattice_coefficient_functional 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖torus_fourier_sum 4 n a t‖ ^ p
      ≤ (((integer_box 4 n).card : ℝ) * lattice_coefficient_functional 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖torus_fourier_sum 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((integer_box 4 n).card : ℝ) * lattice_coefficient_functional 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (fourth_moment_bound_dimension_four hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          lattice_coefficient_functional 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * lattice_coefficient_functional 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (four_dimensional_moment_bound hK hE hS hp hε hn a) blo_104
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (lattice_coefficient_functional 4 n a ^ ((p - 4) / 2) * lattice_coefficient_functional 4 n a ^ 2) := by ring
    _ = _ := by rw [h_loc_20833, h_loc_13243]

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
