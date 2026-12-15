import P.NumberFieldCoordinateConditions_M42693
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def valuation_level_condition : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (T : CompatibleThetaTower S Ω) (c : ℕ),
  T.valuation_bound_with_constant c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.FilteredValuationUnit u β → ∃ (n : ℕ) (g : T.bilinear_indexed_matrix u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.Num_100 u J e₀ θ v → v.domain_vector_condition g (θ * n : ℕ)
