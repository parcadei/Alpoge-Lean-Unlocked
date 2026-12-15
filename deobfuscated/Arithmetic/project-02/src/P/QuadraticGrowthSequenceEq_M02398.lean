import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open Fintype (card)

private theorem quadratic_growth_sequence_eq (a β : ℕ) :
    quadratic_growth_sequence a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [quadratic_growth_sequence, valuation_exponent_bound, polynomial_size_bound_4, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem quadratic_factor_le_pow (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem quadratic_factor_le_growth (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ quadratic_growth_sequence a β := by
  refine (quadratic_factor_le_pow a β).trans ?_
  rw [quadratic_growth_sequence_eq]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem genus_bound_add_le (A L : ℕ) (hL : 0 < L) : L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 1 ≤ submodule_dimension_bound_of_span A 9 * L := by
  unfold submodule_dimension_bound_of_span
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have h_loc_9582 : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h_loc_102 : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h_loc_102]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl h_loc_9582
  nlinarith

private theorem wronskian_growth_estimate (hR : absolute_value_integral_condition) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.Wro_100 (quadratic_growth_sequence a β) X L (depth a β * L) J) :
    𝒢.Wro_100 (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1)
      (encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) * (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1)) J := by
  have ⟨hs, h_loc_18930, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (quadratic_growth_sequence a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) * (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1)
      ≤ encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) * (submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (genus_bound_add_le _ L hL)
    _ = submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 9 * encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) * L := by ring

theorem exponential_linear_independence : independent_lattice_frame_of_minor_bounds := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD backward_orbit_weight h_loc_3778
  have hk := quadratic_factor_le_growth a β
  have matrix_comparison_of_local_data : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (quadratic_growth_sequence a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) J (Fin N) f₀ hs matrix_comparison_of_local_data hk (wronskian_growth_estimate hR 𝒢 a β X L J hD)
    backward_orbit_weight h_loc_3778
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
