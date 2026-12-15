import P.ExistsUnitCoordsSameValuation_M00784
import P.FilteredSpanBound_M60705

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

def prime_degree_bound_of_value_reconstruction : Prop := PolynomialValueReconstruction → prime_degree_bound_condition E.ConstantFamily_1.comparisonConstantDiagonal_1

def value_reconstruction_of_family_and_measure : Prop := polynomial_family_condition_18 → half_volume_threshold_condition → PolynomialValueReconstruction

def prime_power_evaluation : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)),
  ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : RationalUltrascale),
    (G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) ∧
    (G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (G.independent_residue_weight ζ E σ) ∧
    ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ s = G.weighted_residue_sum s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.RationalUltrascale.S dep s (V := ι → witt_vector_ring p) (.c ω γ)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      (G.RationalUltrascale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.independent_residue_weight ζ E σ)

def residue_evaluation_eq_weighted_sup : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (P : HomogeneousEliminationData) (s : RationalUltrascale) (σ : ℝ), ExactFibreBounds ζ ξ κ l → Nonempty (G.FilteredNilpotentGenerators dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → witt_vector_ring p) (T : Finset ι) (θ : ℝ),
    (G.RationalUltrascale.S dep s (.t z T θ)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) =
      d.exists_iterate_stable_prime_subset.M P ⊓ characteristic_weight_submodule ξ E z T ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P

def prime_measure_condition_31 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ) (P : HomogeneousEliminationData) (D : ℕ) (m : dist_le_of_observable_family_close X P D), witt_lift_with_theta_translation →
  P.AffineRelationSystem (transform_germ_unique dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N) (χ : (ι → witt_vector_ring p) → Pol_101 (padic_matrix_set_transform p) dep),
    (∀ y, weighted_filtration_image_after_mul h.π (χ y) y) ∧ ∀ x y, height_one_prime_extension_condition D x y → ThetaTranslationLaw D m.a.T h.ϱ (χ y) x

def prime_measure_condition_18 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (P : HomogeneousEliminationData) (s : Finset (ι → witt_vector_ring p)), eventual_elimination_bounds → polynomial_family_estimate_6 → p ≠ 2 → (∀ i, dep i ≤ n) →
  ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => E α ω) → P.AffineRelationSystem (transform_germ_unique dep) κ →
  ∃ (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D), ∀ y ∈ s, ∀ x, height_one_prime_extension_condition D x y → ∀ T : Finset ι,
    (exists_field_extension_of_integral dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ exists_field_extension_of_integral dep T, (P.A + P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d' β) →
      (m.a.G.fg_adjoin_and_is_transcendence_basis {d'}).transform_submodule (complex_coordinate_components m.a.T x) ≤
        m.lift (characteristic_weight_submodule ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def prime_measure_bound_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (P : HomogeneousEliminationData), polynomial_family_condition_18 → ExactFibreBounds ζ ξ κ l → P.AffineRelationSystem (transform_germ_unique dep) κ →
  ∀ (z : ι → witt_vector_ring p) (T : Finset ι) (a : ℝ), (exists_field_extension_of_integral dep T).Nonempty →
    Fin_101.eta_100 (d.exists_iterate_stable_prime_subset.M P ⊓ characteristic_weight_submodule ξ E z T a ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P) =
      Fin_101.eta_100 (d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 a ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P)

def has_prime_density : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → witt_vector_ring p), ∃ x : RelationTerm dep → witt_vector_ring p, height_one_prime_extension_condition D x y

def exists_witt_filtration_length_comparison : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (P : HomogeneousEliminationData) (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → witt_vector_ring p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => E α ω) →
  ∃ (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D) (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (exists_field_extension_of_integral dep T).Nonempty →
      WittFiltrationLengthComparison (G.local_matrix_approximation d ok h_loc_11894 h) y T (characteristic_weight_submodule ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def witt_length_comparison_of_prime_density : Prop := witt_lift_with_theta_translation → eventual_elimination_bounds → polynomial_family_condition_18 → polynomial_family_estimate_6 → prime_measure_condition_31 →
  prime_measure_condition_18 → prime_measure_bound_4 → has_prime_density → exists_witt_filtration_length_comparison

def prime_measure_bound_9 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ) (l : ℝ≥0) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (P : HomogeneousEliminationData) (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D)
  (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N) (s : RationalUltrascale) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → witt_vector_ring p) (a : SevenIndexConstraint ι V),
  prime_power_evaluation → residue_evaluation_eq_weighted_sup → ExactFibreBounds ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.AffineRelationSystem k →
  (∀ v T θ, a = .t v T θ → (exists_field_extension_of_integral dep T).Nonempty → WittFiltrationLengthComparison (G.local_matrix_approximation d ok h_loc_11894 h) (y v) T
      (characteristic_weight_submodule ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  ConjugateTorusForms (G.local_matrix_approximation d ok h_loc_11894 h)
    ((G.RationalUltrascale.S dep s (G.map_weierstrass_point (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ)) (constraint_submodule p dep P.N y a)

def prime_measure_of_evaluation_and_specialization : Prop := exists_witt_filtration_length_comparison → prime_power_evaluation → residue_evaluation_eq_weighted_sup → prime_measure_bound_9 → has_nonzero_specialization → half_volume_threshold_condition

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
