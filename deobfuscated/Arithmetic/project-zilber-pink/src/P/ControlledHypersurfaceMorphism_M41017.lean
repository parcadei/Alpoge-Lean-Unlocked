import P.ExistsBoundedPowerMajorant_M99922

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 ArithmeticLinearRelations Matrix
variable (S : DerivationEmbeddingInvariance)
structure Con_100 {D D' : IsHypersurfacePresentation} (𝒰 : Set (RootCorootAxioms D'.n)) (R : ℕ) (α : indexed_polynomial_row.ThetaOrbitSeparation D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.hypersurface_root_condition D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.subalgebra_compatibility U₀ N) ∧ ∀ γ ∈ D'.norm_kronecker_eq_mul 3,
    D'.Sub (U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin) → fib_100.finite_index_span_condition (U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (R * R ^ 2) → U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin ∈ 𝒰
  derivation_eq_on_transcendence_basis : ReductionBounds D' R ∧ prime_matrix_lifting_condition D' R
  ht : general_linear_norm_condition R (theta_separation_matrix S D D' α) ∧ general_linear_norm_condition R (global_valuation_specialization S D')
def matrix_norm_bound_of_finite_decomposition : Prop := ∀ (D : IsHypersurfacePresentation) R R' (ι : Type) [Fintype ι] (E : ι → IsHypersurfacePresentation) (α : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation D (E j)) (β : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation (E j) D) (𝒰 : ∀ j, Set (RootCorootAxioms (E j).n)),
  ContainsSpecialLinear_1 R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, Con_100 S (𝒰 j) R (α j) ∧ IteratedIdealBounds R (β j) ∧ ∀ W ∈ 𝒰 j, general_linear_norm_condition R' (algebraic_matroid_rank_union_adjoin S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    general_linear_norm_condition R' (modular_divisibility_specialization S (E j) (E j') W W')) → (∀ U y, finite_scale_index.E.embedded_point_condition D U y → Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → general_linear_norm_condition (A 99 R') (arithmetic_valuation_witness_predicate S D)
end PolynomialMethods.number_field_polynomial_bound
