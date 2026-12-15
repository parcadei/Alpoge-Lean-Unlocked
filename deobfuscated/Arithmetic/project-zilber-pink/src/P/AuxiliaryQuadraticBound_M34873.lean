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
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

lemma exists_constant_for_finite_encoding_bound (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), finite_encoding_bound 𝒜 c nR N (valuation_bound_polynomial_eval π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    finite_encoding_bound 𝒜 c' nR (N + 6 * B) (valuation_bound_polynomial_eval fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (valuation_bound_polynomial_eval π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) scaled_pair_sum V hV
    (bounded_polynomial_eval_injective π) (fun k _ o => (h3 k o).map fun m => (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ => h4 k) hK (fun ω hω => by simpa using exists_quartic_decomposition (n := fun k o => n k o ω) (h5 ω hω) hB)
    (fun ω hω => ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [has_normalized_inverse_data.coordinate_weight, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

lemma exists_replicated_family_estimate (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, finite_pair_substitution_estimate hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := exists_constant_for_finite_encoding_bound D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K log_growth_bound_1 s B measure_element Φ _ _ _ sd hΦ h => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_arg_4041, ⟨Y, _, e, h_arg_8994, comm⟩, state, wedge_derivative_formula⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (wedge_derivative_formula.trans hΦ)
  refine ClosedProjectiveEmbedding.mono ⟨X, _, ‹_›, fun k => π k.1, _, h_arg_4041, ⟨Y, _, e, h_arg_8994, fun k => comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left log_growth_bound_1 (by omega))
    (one_mul measure_element).ge le_rfl
  simpa [Fintype.card_sigma] using
    auxiliary_quadratic_bound hr h_arg_4041 wedge_derivative_formula (Nat.le_add_left _ (c' + 6))

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
