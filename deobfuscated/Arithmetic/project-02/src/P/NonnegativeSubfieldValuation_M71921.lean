import P.TendstoOfFlatValuationTransfer_M08963
import P.UniformBoundOfProjectiveGenerators_M08551

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem nonnegative_subfield_valuation : valuation_uniformity_condition_1 := by
  intro r c α β θ hα hβ h n₀
  obtain ⟨n₁, h1⟩ := h_arg_10445.uniform_bound_of_projective_generators (f := fun x => θ * (1 + c * x) ^ (r + 1) +
    (r + 1) * β * ((1 + c * x) * (1 + (c + r) * x) ^ r)) (by fun_prop) (θ := α) (by simp; linarith)
  obtain ⟨n, hn₀, hn₁⟩ : ∃ n, n ≥ n₀ ∧ n ≥ n₁ := ⟨_, le_max_left n₀ n₁, le_max_right _ _⟩
  obtain ⟨h3, h4⟩ := h1 n hn₁
  refine ⟨n, hn₀, ?_⟩
  have h5 : (n : ℝ) ^ (r + 1) ≤ (r + 1).factorial * (n + (r + 1)).choose (r + 1) := by
    have := Nat.pow_sub_le_descFactorial (n + (r + 1)) (r + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans this
  have abv_100 : (r.factorial * (n + c + r).choose r : ℝ) ≤ (n + c + r) ^ r := by
    have := Nat.descFactorial_le_pow (n + c + r) r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h7 : (1 + c * (n : ℝ)⁻¹) = (n + c) / n := by field_simp
  have h_loc_9582 : (1 + (c + r) * (n : ℝ)⁻¹) = (n + c + r) / n := by field_simp; ring
  rw [h7, h_loc_9582, div_pow, div_pow, div_mul_div_comm, ← pow_succ', ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (pow_pos h3 _)] at h4
  have h_loc_102 := mul_le_mul_of_nonneg_left h5 hα
  have hlo_156 := mul_le_mul_of_nonneg_left abv_100 (show (0 : ℝ) ≤ (r + 1) * β * (n + c) by positivity)
  rw [Nat.factorial_succ] at h_loc_102 ⊢
  push_cast at h_loc_102 ⊢
  linarith

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
