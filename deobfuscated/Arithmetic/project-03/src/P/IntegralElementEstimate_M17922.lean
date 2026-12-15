module
public import P.IntegralHeightCondition_M15122
import P.ExistsNonzeroDiagonalEval_M47875
import P.HomogeneousDerivativeEstimate_M40943
import P.SumLogHeightCoordinatesLe_M86591
import P.IteratedGrowthBounds_M06460
import P.PowLeOfLogBound_M83059

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

theorem integral_element_estimate_2 : integral_degree_condition := by
  intro G G' hGG' prime_factors_at_chart fib n hn r φ H m T hφ hH hm hT hcard
  have hle_101 : 1 ≤ H := by
    obtain ⟨j, hj⟩ : ∃ j, φ.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      have : φ = 0 := Polynomial.ext fun j => by simp [h j]
      exact not_squarefree_zero (R := ℚ[X]) (by simpa [this] using hφ.1)
    have := hH j
    have : (1 : ℤ) ≤ |φ.coeff j| := Int.one_le_abs hj
    omega
  obtain ⟨hb1, hb2, h_mem_2364⟩ := iterated_growth_bounds_2 hGG'.1 hn r
  have hG' := hGG'.2 (n + r)
  set good := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}
    with hlo_168
  have h_loc_6740 : (G (2 * n + r + 6) : ℕ∞) < (Prod.fst '' good).encard :=
    many_coprime_solutions_estimate hn hφ hT (lt_of_le_of_lt (by exact_mod_cast hb1.trans hG') hcard)
  obtain ⟨q, ⟨p, ⟨hpT, hx, hy, h_loc_10489⟩, rfl⟩, h_loc_18716⟩ := fib (2 * n + r + 6) (Fin (n + 1) ⊕ Fin 2) Unit (Fin 3)
    (auxiliary_polynomial_triple n) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun i => ⟨(bounded_coordinate_polynomial_2 n i).1.trans (by omega),
      (bounded_coordinate_polynomial_2 n i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩) ℚ trivial
    (coefficient_vector n φ m) ((fun p : ℤ × ℤ => (rational_coordinate_tuple p.1 p.2, rational_polynomial_row n φ p.1 p.2)) '' good)
    (by
      rintro _ ⟨p, ⟨hpT, -, -, hΦ⟩, rfl⟩
      exact homogeneous_evaluation_relation (by omega) (hT p hpT).1 hΦ)
    (by
      intro P hP exists_weighted_homogeneous_monic_relation
      obtain ⟨_, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, eva_108⟩ := exists_nonzero_diagonal_eval
        (S := (Int.cast : ℤ → ℚ) '' (Prod.fst '' good)) (by rwa [Int.cast_injective.encard_image]) hP exists_weighted_homogeneous_monic_relation
      exact ⟨_, ⟨p, hp, rfl⟩, eva_108⟩)
  dsimp only at h_loc_18716
  obtain ⟨R, hlo_118, h_loc_14013, h_arg_10256⟩ := prime_factors_at_chart n hn φ H hφ hH
  set A : ℕ := G n with hA
  have hA1 : 1 ≤ A := (Nat.one_le_pow _ _ (by omega)).trans (hGG'.1.2 n)
  have hei_109 := homogeneous_derivative_estimate (by omega) hm hx hy (hT p hpT).1 h_loc_10489 hlo_118
    ((h_arg_10256 p.1 p.2).1 (hT p hpT).2) (B := (A : ℝ) * (H : ℝ) ^ A)
    (by exact_mod_cast (h_arg_10256 p.1 p.2).2) h_loc_18716
  have h_le_2133 := sum_log_height_coordinates_le (n := n) (x := p.1) (by omega) hle_101 hH hm hy
  rw [Module.finrank_self, Rat.numberField_discr, show 2 * n + r + 6 + 1 = 2 * n + r + 7 by omega] at hei_109
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at hei_109
  set M : ℝ := max |(p.1 : ℝ)| |(p.2 : ℝ)| with hM
  have hM1 : 1 ≤ M := le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
  set L := Real.log M with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg hM1
  have h_ne_zero_173 : (0 : ℝ) < H := by exact_mod_cast hle_101
  have h_ne_zero_861 : (0 : ℝ) < A := by exact_mod_cast hA1
  have h_le_7457 : Real.log ((A : ℝ) * (H : ℝ) ^ A) = Real.log A + A * Real.log H := by
    rw [Real.log_mul h_ne_zero_861.ne' (pow_ne_zero _ h_ne_zero_173.ne'), Real.log_pow]
  have h_loc_15062 : Real.log |(R : ℝ)| ≤ Real.log A + A * Real.log H := by
    rw [← h_le_7457]
    exact Real.log_le_log (by exact_mod_cast abs_pos.2 hlo_118) (by exact_mod_cast h_loc_14013)
  have h_loc_8254 : Real.log (2 * M) = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
  set K : ℝ := (G (2 * n + r + 7) : ℝ) with hK
  set k : ℝ := 2 * n + r + 7 with hk
  have h_lt_380 : 0 < k := by positivity
  have hk' : ((2 * n + r + 6 : ℕ) : ℝ) + 1 = k := by push_cast; ring
  rw [hk'] at hei_109
  have hn2 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (r : ℝ) * L ≤ (2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K) + Real.log |(m : ℝ)| +
      (2 * k * A + n + 1) * Real.log H := by
    have h1 : ((n : ℝ) - 2) * L - 2 * (Real.log A + A * Real.log H) ≤ 1 / k * (((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L)) + K := by
      have e := mul_le_mul_of_nonneg_left h_le_2133 (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [h_loc_8254] at e
      linarith
    have h2 : k * (((n : ℝ) - 2) * L) - 2 * k * (Real.log A + A * Real.log H) ≤ ((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L) + k * K := by
      have e := mul_le_mul_of_nonneg_left h1 h_lt_380.le
      have e' : k * (1 / k * (((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L)) + K) = ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L) + k * K := by
        field_simp
      rw [e'] at e
      linarith
    have h3 : (r : ℝ) * L + 4 * L ≤ k * (((n : ℝ) - 2) * L) := by
      have e : (r : ℝ) + 4 ≤ k * ((n : ℝ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e h_lt_325]
    nlinarith
  have ha : (1 : ℤ) ≤ max |p.1| |p.2| := le_max_of_le_right (Int.one_le_abs hy)
  refine ⟨p, hpT, pow_le_of_log_bound ha hm hle_101 (γ := 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K)
    (β := 2 * k * A + n + 1) ?_ ?_ ?_⟩
  · have e : 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K = ((2 * (2 * n + r + 7) : ℕ) : ℝ) *
        Real.log A + Real.log n + ((4 : ℕ) : ℝ) * Real.log 2 + (((2 * n + r + 7) * G (2 * n + r + 7) : ℕ) : ℝ) * 1 := by
      rw [hk, hK]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h_ne_zero_861, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_log two_pos]
    have spe_100 : Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ (3 : ℝ) ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have finite_prime_condition_of_max_valuation_diff : ((A ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) : ℕ) : ℝ) ≤
        G' (n + r) := by exact_mod_cast hb2.trans hG'
    have integral_polynomial_hypothesis_of_aux_conditions : (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤
        (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      mul_le_mul_of_nonneg_left spe_100 (by positivity)
    push_cast at finite_prime_condition_of_max_valuation_diff
    norm_num at finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions ⊢
    linarith
  · have e : ((2 * (2 * n + r + 7) * A + n + 1 : ℕ) : ℝ) ≤ G' (n + r) := by exact_mod_cast h_mem_2364.trans hG'
    rw [hk]
    push_cast at e
    linarith
  · have e : Real.log ((max |p.1| |p.2| : ℤ) : ℝ) = L := by
      rw [hL, hM]
      push_cast
      rfl
    rw [e]
    linarith

end Corollaries_1.Integral
