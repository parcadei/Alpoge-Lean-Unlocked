module
public import P.PrimeLocalProjector_M02036

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition
open Dual
open scoped NNReal

def algebraic_independence_transfer_1 : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def projected_element_mem_subfield_closure : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra base_field Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → laurent_series_embedding_condition (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → SemilinearNormComparison.prime_local_projector w (l x) ∈ Subfield.closure (SemilinearNormComparison.prime_local_projector w '' (l '' S))

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_of_composition
