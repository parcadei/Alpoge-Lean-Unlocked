import P.DisjointAverageNormDistBounds_M97399
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open IntermediateField Filter ValuedFieldExtensions_6 Submodule Set
def intermediate_field_valuation_condition_20 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, DifferentialGeneratingSystem (k := ℚ) z D) ∧ ∀ z' D, DifferentialGeneratingSystem (k := ℚ) z' D → exists_section_derivative_matrix D z ≠ 0
def valuation_subring_extension_condition : Prop := ∀ (E L σ : Type) [Field E] [BoundedProductRing E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), DifferentialGeneratingSystem (k := ℚ) Z D₀ → SeparatingLiftFamily ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, is_adapted_valuation_tuple ℚ O u → eval_coordinate_pair D u ≠ 0 ∧ ∃ u' i D', DifferentialGeneratingSystem (k := ℚ) u' D' ∧ Isr_100 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (exists_section_derivative_matrix D' Z * u' i) * eval_coordinate_pair D u)
def eval_zero_set_volume_zero : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → sup_coordinate_valuation O x ^ s ≤ sup_coordinate_valuation O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def trace_mem_span_pow_of_valuation_bounds : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (sup_coordinate_valuation O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
