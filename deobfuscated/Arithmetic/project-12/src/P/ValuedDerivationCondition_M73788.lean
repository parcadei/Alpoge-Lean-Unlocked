import P.FieldValuedPoint_M60413

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations

def valued_derivation_condition_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ valuation_constraint D w δ q (u ∘ σ) E ∧ exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D w δ u

def field_valuation_bound_1 : Prop := Loc → Val fun D u w δ q => w (u 0) < n746359 w u → w (u 1) < n746359 w u → valued_derivation_condition_1 D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = arithmetic_compatibility_of_three_comparisons D w δ u
def valued_derivation_transfer_zero_to_one : Prop := Loc → Val fun D u w δ q => o153732 D w u < f670928 D w u → w (u 0) = n746359 w u → valued_derivation_condition_1 D w δ q u 0 →
  valued_derivation_condition_1 D w δ q u 1
def maximal_pair_and_strict_ratio_comparison : Prop := Loc → Val fun D u w δ q => ¬ exists_transformed_value_lt_threshold D w u → valued_derivation_condition_1 D w δ q u 0 → valued_derivation_condition_1 D w δ q u 1 →
  ¬ valued_derivation_condition_1 D w δ q u 2 → ¬ valued_derivation_condition_1 D w δ q u 3 → w (u 0) = n746359 w u ∧ w (u 1) = n746359 w u ∧
    (w (u 2) = n746359 w u → w (u 3) = n746359 w u → w (exists_integral_adjoint_separator D (u 0 / u 1)) < w (exists_integral_adjoint_separator D (u 0 / u 3)))
def valued_derivation_condition : Prop := IterateGrowthBounds fun D u => ∀ w, o153732 D w u < f670928 D w u → w (u 0 + u 1) < n746359 w u ∧
  ((∀ i, w (u i) = n746359 w u) → w (exists_integral_adjoint_separator D (u 0 / u 1)) < w (exists_integral_adjoint_separator D (u 0 / u 3)))
def valuation_estimate_condition : Prop := field_valuation_bound_1 → valued_derivation_transfer_zero_to_one → maximal_pair_and_strict_ratio_comparison → valued_derivation_condition → local_polynomial_estimate

end w_arith.LevelSeven_1
