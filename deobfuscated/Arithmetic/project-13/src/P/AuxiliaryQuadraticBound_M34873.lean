module

public import P.MaxEntryValuationLtInverseBound_M66888

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

private lemma auxiliary_quadratic_bound {x d r c t : ℕ} {Ψ Φ measure_element : ℝ} (hr : 0 < r) (hx : x ≤ measure_element) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * measure_element ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * measure_element ^ 2 := by gcongr

lemma exists_constant_for_finite_encoding_bound (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), finite_encoding_bound 𝒜 c nR N (valuation_bound_polynomial_eval π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → finite_encoding_bound 𝒜 c' nR (N + 6 * B) (valuation_bound_polynomial_eval fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, h_loc_17128, ref, state, bounded_labels_of_atlas, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (valuation_bound_polynomial_eval π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) scaled_pair_sum V ref (bounded_polynomial_eval_injective _)
    (fun k _ o => (bounded_labels_of_atlas k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl h_loc_17128 le_rfl le_rfl le_rfl
  · simpa using exists_quartic_decomposition (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [has_normalized_inverse_data.coordinate_weight] using sq ω hω

lemma exists_replicated_family_estimate (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, finite_pair_substitution_estimate hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := exists_constant_for_finite_encoding_bound D hr c
  obtain ⟨t, h1, abv_100, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, ⟨Y, _, e, h_arg_8994, comm⟩, state, wedge_derivative_formula⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, h_arg_8994.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.mul_succ_lt_capacity h1) (wedge_derivative_formula.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have h_loc_10676 : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [h_loc_10676]
  exact auxiliary_quadratic_bound hr h_arg_4041 wedge_derivative_formula hd

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
