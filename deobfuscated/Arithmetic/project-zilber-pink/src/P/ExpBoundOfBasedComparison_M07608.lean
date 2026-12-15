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
  simp only [fiber_support_card, wt, Finset.card_filter]
  exact (Fintype.sum_prod_type (f := fun p : modular_matrix_space T × Q => if S p = 1 then (1 : ℕ) else 0)).symm

lemma exists_balanced_sum_decomposition (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : modular_matrix_space T₁ → modular_matrix_space T) (ι₂ : modular_matrix_space T₂ → modular_matrix_space T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : modular_matrix_space T → ℕ) (g : modular_matrix_space T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  have hT : T / 2 + (T - T / 2) = T := by omega
  let σ : Fin (T / 2) ⊕ Fin (T - T / 2) ≃ Fin T := finSumFinEquiv.trans (finCongr hT)
  let Φ : modular_matrix_space (T - T / 2) × modular_matrix_space (T / 2) ≃ modular_matrix_space T := (Equiv.prodComm _ _).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (σ.arrowCongr (Equiv.refl _)))
  refine ⟨T / 2, T - T / 2, fun d i => Sum.elim d (0 : Fin (T - T / 2) → ZMod 2) (σ.symm i),
    fun e i => Sum.elim (0 : Fin (T / 2) → ZMod 2) e (σ.symm i),
    by omega, by omega, hT, fun n g => ?_⟩
  calc _ 
      = ∑ p, n (g - Φ p) := by
        rw [Fintype.sum_prod_type]
        refine Fintype.sum_congr _ _ fun e => Fintype.sum_congr _ _ fun d => congrArg n ?_
        ext i
        rcases h : σ.symm i with j | j <;> simp [Φ, h]
    _ = ∑ x, n (g - x) := Φ.sum_comp fun x => n (g - x)
    _ = ∑ g, n g := (Equiv.subLeft g).sum_comp n

variable [Val]

theorem exp_bound_of_based_comparison : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : modular_matrix_space t → modular_matrix_space T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (modular_matrix_space T × Q → F) → Prop) (ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      modular_coordinate_change_condition (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * fiber_support_card (exists_full_root_presentation S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, fiber_support_card S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, hc, commuting_matrix_polynomial_relation⟩ := eventually_transfer_to_alg_closed_fields
  refine ⟨c, hc, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have hD : card (modular_matrix_space t) = 2 ^ t := by simp [FiniteModularCombinatorics.modular_matrix_space]
  obtain ⟨P, _, ν, col, hP, h_loc_6271, hcol⟩ := commuting_matrix_polynomial_relation Q Kv (modular_matrix_space t) j a k hQ hk (by rw [hD]; exact ht)
  have hC := h_loc_6271.shift (T := T) fun p => ι (col p)
  refine ⟨P, inferInstance, fun _ => ∀ _ : modular_matrix_space T, True, shift ν fun p => ι (col p), hP, fun S g => trivial, hC,
    fun S g => ?_⟩
  have hw := shifted_presentation_weight_bound col ι (hC.1 S fun _ => trivial) g
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [Finset.mul_sum]
  calc _ ≤ ∑ d : modular_matrix_space t, c * (j + 1) * (2 * fiber_support_card S (g - ι d) + a) :=
        Finset.sum_le_sum fun d _ => by rw [← hD]; exact hcol _ d
    _ = c * (j + 1) * (2 * ∑ d, fiber_support_card S (g - ι d) + 2 ^ t * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hD,
          smul_eq_mul]

omit [Val] in
lemma fiber_weight_counting_bound {T T₁ T₂ b a a' w : ℕ} {ι₁ : modular_matrix_space T₁ → modular_matrix_space T} {ι₂ : modular_matrix_space T₂ → modular_matrix_space T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : modular_matrix_space T → ℕ} (g : modular_matrix_space T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have hcard : Fintype.card (modular_matrix_space T₂) = 2 ^ T₂ := by simp [FiniteModularCombinatorics.modular_matrix_space]
  have hP : (2 : ℕ) ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have hsum : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (2 * w + 2 ^ T * a) := by
    rw [Finset.mul_sum]
    calc ∑ e, 2 ^ T₁ * n₁ (g - ι₂ e) ≤ ∑ e, b * (2 * ∑ d, n₀ (g - ι₂ e - ι₁ d) + 2 ^ T₁ * a) :=
          Finset.sum_le_sum fun e _ => h₁ _
      _ = b * (2 * w + 2 ^ T * a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
          hcard, smul_eq_mul, hP]
        ring
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ T)
  calc 2 ^ T * n₂ g ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := by
        rw [hP, mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ = 2 * b * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + b * b * a * 2 ^ T := by rw [hP]; ring
    _ ≤ 2 * b * (b * (2 * w + 2 ^ T * a)) + b * b * a * 2 ^ T := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
    _ ≤ 2 * b * (b * (2 * (2 * a' * 2 ^ T) + 2 ^ T * a')) + b * b * a' * 2 ^ T := by gcongr
    _ = 2 ^ T * (11 * b ^ 2 * a') := by ring

end FiniteIndexSet_2
end
end Ari_102.PolynomialEliminationData
