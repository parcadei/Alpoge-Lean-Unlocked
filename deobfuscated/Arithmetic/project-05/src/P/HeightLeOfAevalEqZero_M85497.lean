module
public import P.ExistsHomogeneousSubstitution_M64125

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

theorem height_le_of_aeval_eq_zero {q : ℚ[X]} {e H : ℕ} (tan_101 : q ≠ 0) (hq : rational_polynomial_bounds q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ adic_height_bound e H := by
  have hq' := hq
  obtain ⟨m, hm0, h_loc_17746, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 h_loc_17746
  have h1 : rational_polynomial_bounds (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := height_rational_map_error_le (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have h_ne_zero_449 : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact tan_101 (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have h_loc_19600 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left h_loc_19600 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_ne_zero_449)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ adic_height_bound e H := h

end Corollaries_1
