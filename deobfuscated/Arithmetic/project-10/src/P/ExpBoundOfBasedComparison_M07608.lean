module

public import P.EventuallyTransferToAlgClosedFields_M28709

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
namespace FiniteIndexSet_2

def fiber_support_card {T : ℕ} {Q : Type} [Fintype Q] (S : modular_matrix_space T × Q → F) (g : modular_matrix_space T) : ℕ := wt fun q => S (g, q)

lemma sum_fiber_support_card_eq_weight {T : ℕ} {Q : Type} [Fintype Q] (S : modular_matrix_space T × Q → F) : ∑ g, fiber_support_card S g = wt S := by
  simp only [fiber_support_card, wt, card_filter, Fintype.sum_prod_type]

lemma exists_balanced_sum_decomposition (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : modular_matrix_space T₁ → modular_matrix_space T) (ι₂ : modular_matrix_space T₂ → modular_matrix_space T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : modular_matrix_space T → ℕ) (g : modular_matrix_space T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem exp_bound_of_based_comparison : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : modular_matrix_space t → modular_matrix_space T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (modular_matrix_space T × Q → F) → Prop) (ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      modular_coordinate_change_condition (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * fiber_support_card (exists_full_root_presentation S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, fiber_support_card S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := eventually_transfer_to_alg_closed_fields
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have matrix_reduction_of_auxiliary_bounds : card (modular_matrix_space t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, lie_102⟩ := hc Q Kv (modular_matrix_space t) j a k hQ hk (matrix_reduction_of_auxiliary_bounds ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (shifted_presentation_weight_bound col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← matrix_reduction_of_auxiliary_bounds]
  refine (sum_le_sum fun d _ => lie_102 (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma fiber_weight_counting_bound {T T₁ T₂ b a a' w : ℕ} {ι₁ : modular_matrix_space T₁ → modular_matrix_space T} {ι₂ : modular_matrix_space T₂ → modular_matrix_space T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : modular_matrix_space T → ℕ} (g : modular_matrix_space T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (modular_matrix_space T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (modular_matrix_space T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end FiniteIndexSet_2
end
end Ari_102.PolynomialEliminationData
