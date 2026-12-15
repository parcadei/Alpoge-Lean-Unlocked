module
public import P.BranchedFiberData_M14232
import P.TendstoOfFlatValuationTransfer_M82510

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem exists_sign_labeling (h : modular_submodule_condition) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, sign_labeling_condition x K C C' β n φ := by
  obtain ⟨n₁, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing (12 * (x + 1) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn => ?_⟩
  have integral_finset : 1 ≤ C' := le_trans (by nlinarith) hC'
  have h_loc_14487 : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn₀ : (n₁ + 6 * (x + 1) * (b₀ + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ h_loc_14487) hn
  obtain ⟨B, hG, hB⟩ := exists_prime_window_generators (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC integral_finset (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by rw [add_mul])
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have h_le_2848 : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    have := Nat.mul_le_mul_left (6 * (x + 1)) (show n / (6 * (x + 1)) + 1 ≤ 2 * (n / (6 * (x + 1))) by omega)
    linarith
  have h_loc_13390 : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    (Nat.mul_le_mul_left β h_le_2848).trans_eq (by ring)
  have h2 := hb₀ (n / (6 * (x + 1))) (by omega)
  rw [pow_one] at h2
  refine indexed_series_transform.marked_generator_bound hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp only [AnalyticParametrization, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
  rw [pow_add]
  omega

end
end Ari_102.PolynomialEliminationData
