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

theorem exists_partial_injective_family : ∃ c, ∀ (J coordinate_bilinear_form Kv : Type) [Fintype J] [Fintype coordinate_bilinear_form] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option coordinate_bilinear_form → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : coordinate_bilinear_form → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      joint_weight_filtration (c * q ^ 2 * card J * (card coordinate_bilinear_form + card Kv + 1)) fun x : Bool × J × Option coordinate_bilinear_form ⊕ J ⊕ Bool × J × Kv → F =>
        algebraic_independent_of_adjoin_eq_top ((∀ a, x (.inr (.inl a)) = algebraic_independent_of_adjoin_eq_top (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exists_full_root_presentation (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := exists_uniform_partial_matching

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
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := exists_partial_injective_family
  Place_1.exists_bounded_encoding h

theorem finite_family_height_bound {T' l T : ℕ} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Q : Type) [Fintype Q] (S : modular_matrix_space l → Prop) :
    differential_height_functional_condition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : modular_matrix_space T → modular_matrix_space l × Q ⊕ Q × {j // S j} → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := residual_indicator_formula ε Q S

end
end Ari_102.PolynomialEliminationData
