import P.WittCoordinateLift_M74378
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.phase_coefficient_condition
open MvPolynomial DynamicalSetting_1 Ana_100.A estimate_le_of_index_le.ConvexCoordinateChart
def DerivationPlaceConditions (Γ : BoundedCoefficientFamily) {N d : Γ.α → ℕ} (f : ∀ a, ProjectiveEndomorphismData ℂ (N a) (d a)) : Prop := GeometricallyPrimeLinearPresentation Γ N ∧ GeometricallyPrimeLinearPresentation Γ d ∧ complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def polynomial_elimination_hypothesis : Prop := NormalLevelSubgroup → derivation_tower_condition_1 fun Γ ι _ _ => ∀ n, GeometricallyPrimeLinearPresentation Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ m, GeometricallyPrimeLinearPresentation Δ m → DefinableFormula Δ fun b => Φ (σ b) (m b)) → DefinableFormula Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, period_endomorphism_algebra (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → PadicComplexValuation (ι a)) → Prop), SelfAdjointLieProjection Γ κ →
    (∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ P : ∀ b, κ (σ b) → PadicComplexValuation (ι (σ b)), (complex_coordinate_families_condition (Δ.reindex_sigma_of_admissible fun b => κ (σ b)) fun z => P z.1 z.2) → DefinableFormula Δ fun b => Φ (σ b) (P b)) →
      DefinableFormula Γ fun a => ∃ P : κ a → PadicComplexValuation (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), RationalBoxApproximation Γ U → (∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), RationalBoxApproximation Δ S → DefinableFormula Δ fun b => Φ (σ b) (S b)) →
    DefinableFormula Γ fun a => ∃ S, BoundedProjectionData (n a) (U a) S ∧ Φ a S
def normal_level_definability_and_projection : Prop := NormalLevelSubgroup → (∀ Γ n F, GeometricallyPrimeLinearPresentation Γ n → IsTerm Γ F → DefinableFormula Γ fun a => Pol_100 (n a) (F a)) ∧ (derivation_tower_condition_1 fun Γ ι _ _ => ∀ n (P : ∀ a, PadicComplexValuation (ι a)), GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_families_condition Γ P →
    (DefinableFormula Γ fun a => P a = 0) ∧ (DefinableFormula Γ fun a => total_degree_and_coeff_size_bound (n a) (P a)) ∧ DefinableFormula Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (WittCoordinateLift (N a))), GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ N → RationalBoxApproximation Γ Z → (DefinableFormula Γ fun a => Sized_1 (n a) (Z a)) ∧ RationalBoxApproximation Γ fun a => exists_bounded_galois_extension (n a) (Z a)) ∧
  ∀ k N (Y : Set (WittCoordinateLift N)), N ≤ k → Sized_1 k Y → BoundedProjectionData ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def multivariate_degree_condition_17 : Prop := NormalLevelSubgroup → ∀ (Γ : BoundedCoefficientFamily) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, ProjectiveEndomorphismData ℂ (N a) (d a) → Prop, GeometricallyPrimeLinearPresentation Γ N → GeometricallyPrimeLinearPresentation Γ d →
    (∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ f : ∀ b, ProjectiveEndomorphismData ℂ (N (σ b)) (d (σ b)), DerivationPlaceConditions Δ f → DefinableFormula Δ fun b => Φ (σ b) (f b)) → DefinableFormula Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, ProjectiveEndomorphismData ℂ (N a) (d a), DerivationPlaceConditions Γ f → (∀ Δ σ, DifferentialLieComparison Γ Δ σ → DerivationPlaceConditions Δ fun b => f (σ b)) ∧ ∀ n, GeometricallyPrimeLinearPresentation Γ n →
    (∀ x, complex_coordinate_condition Γ x → complex_coordinate_condition Γ fun a => (f a).cont_diff_at_complex_linear_apply^[n a] (x a)) ∧ (RationalBoxApproximation Γ fun a => iterate_coordinate_locus (f a) (n a)) ∧ (DefinableFormula Γ fun a => projective_endomorphism_condition_2 (n a) (f a)) ∧ DefinableFormula Γ fun a => complex_polynomial_family_condition (n a) (f a)
def period_polynomial_condition : Prop := NormalLevelSubgroup → (derivation_tower_condition_1 fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), GeometricallyPrimeLinearPresentation Γ n → RationalBoxApproximation Γ U → RationalBoxApproximation Γ Z → (DefinableFormula Γ fun a => BoundedProjectionData (n a) (U a) (Z a)) ∧ DefinableFormula Γ fun a => root_algebra_compatibility (n a) (Z a)) ∧
  ∀ Γ n N M, GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ N → GeometricallyPrimeLinearPresentation Γ M → (∀ Z : ∀ a, Set (WittCoordinateLift (N a)), RationalBoxApproximation Γ Z → DefinableFormula Γ fun a => is_projective_tensor_power (n a) (Z a)) ∧ (RationalBoxApproximation Γ fun a => encard_bounded_polynomial_pairs_le ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (IsRationalIsomorphismWithDenominators (N a) (M a)), RationalBoxApproximation Γ Z → DefinableFormula Γ fun a => coordinate_scale_bound (n a) (Z a)
def affine_embedding_principle (Φ : ∀ (Γ : BoundedCoefficientFamily) {N d : Γ.α → ℕ}, (∀ a, ProjectiveEndomorphismData ℂ (N a) (d a)) → (∀ a, Set (WittCoordinateLift (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  NormalLevelSubgroup → ∀ (Γ : BoundedCoefficientFamily) (N d : Γ.α → ℕ) (f : ∀ a, ProjectiveEndomorphismData ℂ (N a) (d a)) Z n, DerivationPlaceConditions Γ f → RationalBoxApproximation Γ Z → GeometricallyPrimeLinearPresentation Γ n → Φ Γ f Z n
def multivariate_coefficient_condition_6 : Prop := affine_embedding_principle fun Γ _ _ f Z n => DefinableFormula Γ fun a => projective_set_condition (n a) (f a) (Z a)
def multivariate_relation_condition_7 : Prop := affine_embedding_principle fun Γ _ _ f Z n => (DefinableFormula Γ fun a => WeightedIrreducibilityBounds (n a) (f a) (Z a)) ∧ DefinableFormula Γ fun a => PeriodIsogenyData (n a) (f a) (Z a)
def multivariate_uniform_bound : Prop := NormalLevelSubgroup → derivation_tower_condition_1 fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ Λ → complex_coordinate_condition Γ y → DefinableFormula Γ fun a => uniform_number_field_property_2 (n a) (Λ a) (y a)
def level_extension_with_witnesses : Prop := NormalLevelSubgroup → extend_with_witnesses ∧ weierstrass_series_ideal
end estimate_le_of_index_le.phase_coefficient_condition
