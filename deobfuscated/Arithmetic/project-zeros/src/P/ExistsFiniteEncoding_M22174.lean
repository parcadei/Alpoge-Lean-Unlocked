module
public import P.EquivariantPrimeFamilyBound_M44042
public import P.ControlledDifferential_M72641
import P.ExistsComputableBound_M43962
import P.ExistsStripExpPower_M45888
import P.ResidualIndicatorFormula_M65946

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
attribute [local instance] Val.aeval_zero_of_universal_vanishing

theorem exists_finite_encoding : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (modular_matrix_space T × Fin B × Fin π → Fin b → F) → modular_matrix_space T × Fin B × Fin π → modular_matrix_space T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, integral_field_realization_norm_of_coords (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → integral_field_realization_norm_of_coords (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (modular_matrix_space T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → DifferentialHeightData,
        has_prescribed_valuation_exponents (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : modular_matrix_space T × Fin B × Fin π | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : modular_matrix_space T × Fin B × Fin π, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, h⟩ := exists_uniform_partial_matching
  exact Place_1.exists_bounded_encoding (c₁ := c₁) h

theorem finite_family_height_bound {T' l T : ℕ} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Q : Type) [Fintype Q] (S : modular_matrix_space l → Prop) :
    differential_height_functional_condition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : modular_matrix_space T → modular_matrix_space l × Q ⊕ Q × {j // S j} → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  exact residual_indicator_formula ε Q S

end
end Ari_102.PolynomialEliminationData
