import P.Value_M83667
import P.PolynomialSizeBoundsMono_M88914

open NumberField Height Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1

theorem uniform_polynomial_bound_mono {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : smooth_plane_curve_height_bound δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : smooth_plane_curve_height_bound δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem polynomial_bound_of_jump (energy_gap_le_perturbed_norm_sq : absolute_value_growth_condition_2) {H : ℕ → ℕ} (hH : Num_100 H)
    (h : ∀ s g, 0 < g → g ≤ s → sharp_mordell_bound_3 g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    smooth_plane_curve_height_bound δ s (1 / (s + 1)) (jump_1 H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < prime_matrix_condition_of_siegel_geometry δ := Nat.choose_pos (by omega)
  have sq : prime_matrix_condition_of_siegel_geometry δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : prime_matrix_condition_of_siegel_geometry δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine uniform_polynomial_bound_mono (energy_gap_le_perturbed_norm_sq δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have residue_approximation_of_discrete_norm : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.pow_le_iterate_succ_of_prime_power_window (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.iterate_le_iterate_add_1 i residue_approximation_of_discrete_norm)
    have a : small (prime_matrix_condition_of_siegel_geometry δ) ≤ H^[7] s := up (log_parameter_lower_bound hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.pow_le_span_bounded_monomials (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.lev_100 (hH.lev_100 b b) (hH.lev_100 a a)
    have d := hH.lev_100 (hH.up (hH.apply_le_iterate_succ residue_approximation_of_discrete_norm) (by norm_num : 1 + 1 ≤ 10)) (hH.mat_101 (hH.up residue_approximation_of_discrete_norm (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.iterate_pow_le_jump (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem number_field_polynomial_condition_of_bounds {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → smooth_plane_curve_height_bound δ s (1 / (s + 1)) (H s)) :
    number_field_polynomial_condition_25 := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, uniform_polynomial_bound_mono (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
