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
  obtain ⟨c, hc⟩ := exists_dyadic_card_bound
  refine ⟨c + 1, Nat.le_add_left 1 c, ?_⟩
  intro _ DifferentialGeneratingSystem T h i W W' N j k τ τ' w p Q J _ _ hQ blo_104 hN h_loc_15266 h_le_8599 h_loc_10535 h_le_5949 h_loc_8940 h_le_3285 h_loc_15451 hW' h_loc_24806
  obtain ⟨Q', J', _, _, Num_100, hJ', hQ', h_loc_21843, hR⟩ := hc T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (by simpa only [mul_assoc] using blo_104) (by rw [pow_add]; norm_num; omega) h_loc_15266 h_le_8599 h_loc_10535
    (by simp only [Fintype.card_fin]; nlinarith)
  have hQW : card Q' ≤ W' := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (c + 1) * (j + 1) * 2 ^ j * 64)
    calc (c + 1) * (j + 1) * 2 ^ j * 64 * card Q' = (c + 1) * (j + 1) * 64 * (2 ^ j * card Q') := by ring
      _ ≤ (c + 1) * (j + 1) * 64 * (c * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ hQ'
      _ = 64 * (c + 1) * (j + 1) ^ 5 * W * c := by ring
      _ ≤ 64 * (c + 1) * (j + 1) ^ 5 * W * (c + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (c + 1) ^ 2 * (j + 1) ^ 5 * W := by ring
      _ ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * W' := hW'
  have h_le_3282 : card J' ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * N :=
    hJ'.trans (by
      rw [show c * (j + 1) * 2 ^ j * (64 * N) = ((j + 1) * 2 ^ j * 64 * N) * c by ring,
        show (c + 1) * (j + 1) * 2 ^ j * 64 * N = ((j + 1) * 2 ^ j * 64 * N) * (c + 1) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  have hR' := hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (α' := 0)
    (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w))
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + (k + 6) + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + (k + 6) + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (3 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w) := by ring)
    le_rfl
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (2 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w) := by ring)
  exact ⟨Num_100, h_loc_21843, Box.use hR' (h_loc_24806 Q' J' (Fin j ⊕ Fin τ) (Fin w) hQW h_le_3282 (by simp; omega) (by simp))⟩

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
