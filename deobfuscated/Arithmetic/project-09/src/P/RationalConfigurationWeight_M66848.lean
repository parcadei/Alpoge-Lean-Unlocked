module

public import P.TendstoCenteredValueLog_M53265

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

abbrev rational_configuration_weight_1 (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j n : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    (real_matrix_index E → Fin n → matrix_family_index ρ κ I j) → ℚ :=
  weighted_sum_on_count_fibre (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (tendsto_centered_value_log s I E j) n τ

def statistic_error_matrix (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (j : ℕ) : real_matrix_index E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - configuration_statistic (s.x i) I j
  | _, _ => 0

abbrev left_exponent_1 (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev right_coordinate_count (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end Ari_102.FiniteConfigurations
