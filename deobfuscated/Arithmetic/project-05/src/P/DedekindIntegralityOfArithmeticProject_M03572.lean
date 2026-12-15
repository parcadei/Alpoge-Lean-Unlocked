module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

private lemma abs_le_abs_pow (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma rpow_eq_pow_seven (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma weierstrass_invariants_le_of_conductor (K : ℕ → ℕ) (h_loc_8050 : unary_growth_condition (szpiro_bound_of_unary_function K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (stable_subspace_of_commuting_span : IsGloballyMinimal_1 W)
    (hX : weierstrass_conductor_1 W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (szpiro_index_threshold K X : ℤ) := by
  have h := h_loc_8050 0 W hΔ stable_subspace_of_commuting_span
  rw [rpow_eq_pow_seven] at h
  have hN : (weierstrass_conductor_1 W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((szpiro_index_threshold K X : ℕ) : ℝ) := by
    rw [szpiro_index_threshold, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem dedekind_integrality_of_arithmetic_projector : dedekind_and_ideal_conditions_of_projector := by
  intro h_loc_8050
  refine ⟨fun K hK m W hΔ stable_subspace_of_commuting_span => ?_, fun K hK X W hΔ stable_subspace_of_commuting_span hX => ?_⟩
  · refine le_trans ?_ (h_loc_8050 K hK m W hΔ stable_subspace_of_commuting_span)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := weierstrass_invariants_le_of_conductor K (h_loc_8050 K hK) hΔ stable_subspace_of_commuting_span hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (abs_le_abs_pow W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (abs_le_abs_pow W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end Corollaries_1
