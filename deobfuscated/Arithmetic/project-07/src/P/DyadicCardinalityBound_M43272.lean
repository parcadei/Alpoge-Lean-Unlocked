module

public import P.SixthPowerLeWindow_M44782

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

theorem dyadic_cardinality_bound : ∃ l, 1 ≤ l ∧ ∀ [Val] {DifferentialGeneratingSystem : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : FiniteCountingParameters} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    weighted_norm_bound DifferentialGeneratingSystem T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ Num_100 : (modular_matrix_space T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Num_100 S) ∧
      Box DifferentialGeneratingSystem h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : modular_matrix_space T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          algebraic_independent_of_adjoin_eq_top (Num_100 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * modular_differential_height y := by
  obtain ⟨l₀, reindex_coefficients⟩ := exists_dyadic_card_bound
  refine ⟨l₀ + 1, by omega, fun {_ DifferentialGeneratingSystem T h i W W' N j k τ τ' w p} Q J _ _ hQ blo_104 hN hW h_le_8599 hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have analytic_at_of_local_condition : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, Num_100, a1, a2, a3, le_one_sub_inv_mul⟩ := reindex_coefficients T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (blo_104.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW h_le_8599 hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have compact_chart_density_gluing : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨Num_100, a3, Box.use (le_one_sub_inv_mul.mono (Nat.mul_le_mul compact_chart_density_gluing (by simp; omega)) le_rfl
    (Nat.mul_le_mul compact_chart_density_gluing (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
