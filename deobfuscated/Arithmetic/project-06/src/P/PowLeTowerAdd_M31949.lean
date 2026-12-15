import P.HomCongruenceOfTraceNondegenerate_M05927
import P.PolynomialParameterBoundOfPowLe_M20535

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.LogarithmicHeights_1.NaturalArithmetic size_inequalities_of_iteration_hypothesis

namespace iterated_growth_le_vojta_index_bound

variable {P a k : ℕ}

theorem pow_le_tower_add (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ tower_1 1 y) (hk : k ≤ tower_1 1 t) :
    a ^ k ≤ P ^ tower_1 1 (y + t) :=
  (pow_le_pow_mul ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem sum_sq_window_le (g : ℕ) : 10 ^ 15 ≤ submodule_dimension_bound_of_span g 5 ∧ g + 1 ≤ submodule_dimension_bound_of_span g 5 ∧ submodule_dimension_bound_of_span g 3 ≤ submodule_dimension_bound_of_span g 5 ∧ submodule_dimension_bound_of_span g 4 ≤ submodule_dimension_bound_of_span g 5 := by
  unfold submodule_dimension_bound_of_span
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem two_pow_valuation_index_le (g j : ℕ) : 2 ^ valuation_index_bound g j ≤ (j + 2) ^ tower_1 1 (submodule_dimension_bound_of_span g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have exc_100 : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [valuation_index_bound, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) exc_100).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ submodule_dimension_bound_of_span g 5 + 2 ≤ 2 ^ (submodule_dimension_bound_of_span g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := submodule_dimension_bound_of_span g 5)
  have e : 2 ^ (submodule_dimension_bound_of_span g 5 + 2) = 2 ^ submodule_dimension_bound_of_span g 5 * 4 := by rw [pow_add]; norm_num
  omega

end iterated_growth_le_vojta_index_bound

open iterated_growth_le_vojta_index_bound in
theorem finite_place_norm_condition : NumberFieldNorms.iterated_growth_le_vojta_index_bound := by
  intro hF g j
  obtain ⟨h_lt_190, hg, h3, h4⟩ := sum_sq_window_le g
  have hP : 2 ≤ j + 2 := by omega
  have hB := two_pow_valuation_index_le g j
  have hG := (hF 0).2.1 9 (2 ^ valuation_index_bound g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ tower_1 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * submodule_dimension_bound_of_span g 5 := by
    unfold submodule_dimension_bound_of_span
    ring
  rw [combined_growth_factorial_bound, vojta_index_bound, e2, iterated_growth_bound]
  generalize 2 ^ valuation_index_bound g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (CoprimeSumHypotheses.power_growth_bound 0)^[9] B = F at hG ⊢
  generalize submodule_dimension_bound_of_span g 3 = curve_point_vanishing_of_fiber_hypotheses at h3 ⊢
  generalize submodule_dimension_bound_of_span g 4 = integer_ring_criterion_of_saturation at h4 ⊢
  generalize submodule_dimension_bound_of_span g 5 = W at h_lt_190 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ tower_1 1 W := fun h => le_pow_tower hP (le_tower_2 h)
  have polynomial_compatibility_6 : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ tower_1 1 (W + 3) := by
    rw [Nat.zero_add]
    exact add_le_succ_tower (h := 0) hP hB (hT polynomial_compatibility_6) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ tower_1 1 (W + 3 + 64) := hG.trans (pow_le_tower_add (by omega) h1 hE)
  have h_loc_24669 : B * F ≤ (j + 2) ^ tower_1 1 (W + 68) := mul_le_tower_of_bounds (h := 0) hP hB h2 (by omega) (by omega)
  have h_loc_2751 : 1 + B * F ≤ (j + 2) ^ tower_1 1 (W + 69) :=
    add_le_succ_tower (h := 0) hP (hT (by omega)) h_loc_24669 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ tower_1 1 (W + 70) := mul_le_tower_of_bounds (h := 0) hP hB h_loc_2751 (by omega) (by omega)
  have abv_100 : g + B * (1 + B * F) ≤ (j + 2) ^ tower_1 1 (W + 71) :=
    add_le_succ_tower (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ tower_1 1 (W + 72) :=
    add_le_succ_tower (h := 0) hP abv_100 (hT (by omega)) (by omega) (by omega)
  have h_loc_9582 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower_1 1 (W + 72 + 3) :=
    pow_le_tower_add (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ tower_1 1 (W + 76) :=
    mul_le_tower_of_bounds (h := 0) hP (hT h_lt_190) h_loc_9582 (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have hlo_110 : 2 ^ integer_ring_criterion_of_saturation ≤ (j + 2) ^ tower_1 1 W := two_pow_le_tower_pow hP (le_tower_2 h4)
  have hM : curve_point_vanishing_of_fiber_hypotheses + 2 ^ integer_ring_criterion_of_saturation + 1 + 1 ≤ (j + 2) ^ tower_1 1 (W + 3) :=
    add_le_succ_tower (h := 0) (z := W + 3) hP
      (add_le_succ_tower (h := 0) (z := W + 2) hP (add_le_succ_tower (h := 0) (z := W + 1) hP (hT h3) hlo_110
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (curve_point_vanishing_of_fiber_hypotheses + 2 ^ integer_ring_criterion_of_saturation + 1 + 1) + 1 ≤ (j + 2) ^ tower_1 1 (W + 78) :=
    add_le_succ_tower (h := 0) hP (add_le_succ_tower (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have h_loc_295 : tower_1 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have finite_prime_condition_of_max_valuation_diff : tower_1 4 integer_ring_criterion_of_saturation = tower_1 3 (2 ^ integer_ring_criterion_of_saturation) := (tower_comp_eq_tower_add 1 integer_ring_criterion_of_saturation 3).symm
  calc tower_1 3 A + (tower_1 3 curve_point_vanishing_of_fiber_hypotheses + tower_1 4 integer_ring_criterion_of_saturation + 1) ≤ tower_1 3 A + tower_1 3 (curve_point_vanishing_of_fiber_hypotheses + 2 ^ integer_ring_criterion_of_saturation + 1 + 1) := by
        rw [finite_prime_condition_of_max_valuation_diff]
        exact Nat.add_le_add_left (add_one_le_tower_of_le_of_add_one_le (tower_add_le 2 curve_point_vanishing_of_fiber_hypotheses (2 ^ integer_ring_criterion_of_saturation)) le_rfl) _
    _ ≤ tower_1 3 (A + (curve_point_vanishing_of_fiber_hypotheses + 2 ^ integer_ring_criterion_of_saturation + 1 + 1) + 1) := tower_add_le 2 _ _
    _ ≤ _ := tower_mono_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) h_loc_295))

end w_arith.NumberFieldNorms
