import P.DifferentialHeightData_M54904
import P.DifferentialWeierstrassCoordinates_M32608

set_option autoImplicit false
noncomputable section
namespace ValuedSubmodule_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter UniformBounds_1 Classical Pointwise
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
def intermediate_field_submodule_condition_3 : Prop := indexed_derivation_family_condition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, DifferentialSpanCertificate Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → polynomial_variable_condition_1 p y C (GermExpressionBound Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (GermExpressionBound Ω (D <| .inr ·) x θ a 1)
def polynomial_atlas_analytic_regularity : Prop := indexed_derivation_family_condition fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, polynomial_variable_condition_1 p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', CartierOperatorData p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def intermediate_field_submodule_condition_5 : Prop := local_coordinate_bound_of_large_subset → intermediate_field_valuation_condition_22 → intermediate_valuation_condition_36 → intermediate_valuation_bound_16 → intermediate_field_submodule_condition_3 → polynomial_atlas_analytic_regularity → intermediate_valuation_extension_condition_1
def nonvanishing_and_subspace_selection : Prop := indexed_derivation_family_condition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → ProjectiveKobayashiChain (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, matrix_row_condition p y C (W ^ (J - i) * K i) F
def intermediate_submodule_condition : Prop := derivation_tower_condition_1 base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, DifferentialHeightData Ω y D s w a b V → ∀ W : CompatibleLieCongruences base_field, CompatibleValuationFamily W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in InseparableResidueComparison, p % m = 1 → ∃ h ∈ F p, derivation_residue_set (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, derivation_residue_set (W R p) g = derivation_residue_set _ h * derivation_residue_set _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι => ∃ M : Submodule base_field L, M.FG ∧
    (∀ g ∈ M, lie_germ_condition base_field t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in InseparableResidueComparison, p % m = 1 → ∀ [LocalAutomorphismCompatibility (W Ω p) (W L p)] (T : Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = derivation_residue_set _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ derivation_residue_set (W L p) '' M}
def submodule_generation_condition : Prop := intermediate_field_valuation_condition_22 → kronecker_local_valuation_condition → intermediate_valuation_degree_condition → nonvanishing_and_subspace_selection → intermediate_submodule_condition
def submodule_dimension_bound_1 : Prop := intermediate_submodule_condition → intermediate_valuation_specialization_condition
end ValuedSubmodule_1
