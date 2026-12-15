import P.WittRelationValue_M33004

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1 MetricCone

def eventually_exists_witt_unit_expansion : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {κ : ℝ}
  (X : EquivariantPrimeFamily m Ω κ) {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : WittUnitExpansion (n := m + 1) (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D c,
      ∀ ξ, u.U ξ = lie_weight_condition_of_integral_eigenvalues (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D ξ

def prime_residue_lifting_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) (d : ModularDivisibilityData ζ κ j E)
  (D c : ℕ) (u : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D c),
    ∃ w : WittUnitFamily d.exists_iterate_stable_prime_subset D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = ordered_product fun β => ((u β).U (ξ β)).1

def modular_basis_matrix_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → witt_vector_ring p), IntegralDifferentialBasis (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α : G.NormalizedWeightCoordinates dep => Pi.single α (1 : witt_vector_ring p)))

def witt_relation_value_insert : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
  (ξ : local_measure_index W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (y : ι → witt_vector_ring p) (hj : ∀ β : PolynomialElimination_2.RelationTerm dep, β.1.2 < n), SumPullbackCompatibility ζ ξ κ → siegel_uniformization_1 (fun ω α => E α ω) →
    IntegralDifferentialBasis (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α : G.NormalizedWeightCoordinates dep => Pi.single α (1 : witt_vector_ring p))) →
    witt_relation_value_1 ξ E y ∅ = 0 ∧ ∀ (β : PolynomialElimination_2.RelationTerm dep) (T : Finset (PolynomialElimination_2.RelationTerm dep)), β ∉ T →
      witt_relation_value_1 ξ E y (insert β T) =
        ξ E (witt_coordinate_row β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ witt_relation_value_1 ξ E y T

def cone_error_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n)) (d : ModularDivisibilityData ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D c) (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, MatrixNormScaling ((u β).U (ξ β)).1 (d.ranked_value_space_of_polynomial_relations β 0).up (t β) ε) →
    ∀ T, MatrixNormScaling (ordered_product fun β => ((u β).U (ξ β)).1) (analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0) (cone T) (T.card * ε)

def prime_residue_condition_94 : Prop :=
  eventually_exists_witt_unit_expansion → prime_residue_lifting_condition → modular_basis_matrix_condition → witt_relation_value_insert → cone_error_bound → polynomial_family_estimate_6

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
