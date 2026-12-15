import P.ExistsMonicDivisionDegreeBound_M93332
import P.WeightedIrreducibilityBounds_M19216

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData InvolutionPreservingRepresentation tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (rational_coefficient_bound block_mem_lie_algebra_iff)

def PowerSeriesIntegralModel {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, WeightedIrreducibilityBounds Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def siegel_lattice_integrality {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ option_elim_comp_1 I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ option_elim_comp_1 I j) (MvPolynomial.pderiv none (P j))
def product_locus_dimension_bound_1 : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  ScaledLaurentMonomialData Y Z z I P → ContainsSpecialLinear_1 Y → Fintype.card ι ≤ Y → exists_ring_maps_with_nilpotent_images 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, WeightedIrreducibilityBounds Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, exists_monic_division_degree_bound MvPolynomial.X 𝒟 (MvPolynomial.rename (option_elim_comp_1 I j) (P j)) ∈ q) →
      ∀ f ∈ q, exists_monic_division_degree_bound MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ option_elim_comp_1 I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ option_elim_comp_1 I j) (MvPolynomial.pderiv none (P j))) * exists_monic_division_degree_bound y (siegel_lattice_integrality y I P s) f
def number_field_absolute_value_condition_58 : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : Equ_100) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  RationalBoxApproximation X Y (Sum.elim κ x) → ∀ v ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x, PowerSeriesIntegralModel Y (block_mem_lie_algebra_iff κ) (block_mem_lie_algebra_iff x) (block_mem_lie_algebra_iff v)
def absolute_value_extension_condition_21 : Prop := ∀ (ι : Type) [Fintype ι] (k : Equ_100) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), RationalBoxApproximation X Y z →
  (∀ j, WeightedIrreducibilityBounds Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ bounded_evaluation_submodule (exists_ring_maps_with_nilpotent_images 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = block_mem_lie_algebra_iff z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, WeightedIrreducibilityBounds Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def indexed_period_witness_condition (N : ℕ) (T : WittCoordinateLift (g + r)) (c₀ : analytic_index_space r → FiniteRelationWitnesses g M) : Prop := ∀ v : is_admissible_complex_matrix g r M → ℂ,
  PowerSeriesIntegralModel N (fun o : Option (FiniteRelationWitnesses g M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (tangent_minor_cross_identity M (c₀ none) (local_component_lifting T)))
    (fun p => is_admissible_matrix.co M T p / is_admissible_matrix.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : WittCoordinateLift (g + r), Δ.IsSymm ∧ local_component_lifting Δ = 0 ∧ ∀ p, v p = deriv_div_sub_of_eigenvectors M (local_component_lifting T) (c₀ p.1) (nonpos_of_binary_coordinates T p.1) (nonpos_of_binary_coordinates Δ p.1) p.2
def indexed_period_witness_of_nonvanishing : Prop := ∀ g M, Ari_100 7 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ c₀ : analytic_index_space r → FiniteRelationWitnesses g M,
  (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) → indexed_period_witness_condition (E 10 R) T c₀
def submodule_valuation_approximation_condition {ν : Type} {k : Equ_100} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (reduction_of_canonical_height_hypotheses : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (eta_100 : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, eta_100 j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ reduction_of_canonical_height_hypotheses O → v (x j) = 1) ∧ ∀ E R, coordinate_subspace_1 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      FiniteEvaluationScheme v (signed_coordinate_entry_1 eta_100 x d) (coordinate_absolute_weight v eta_100 x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → padic_series_coeff (y / y') ≤ a * Y + n * (ht t + 1)

abbrev ConjugatePeriodLattice (M : ℕ) (T : WittCoordinateLift (g + r)) := {c : analytic_index_space r → FiniteRelationWitnesses g M // ∀ o, is_admissible_matrix.co M T (o, c o) ≠ 0}
instance (T : WittCoordinateLift (g + r)) : Fintype (ConjugatePeriodLattice M T) := Fintype.ofFinite _
structure BoundedCoefficientFamily (g r M : ℕ) (k : Equ_100) (X α : Type) where
  T : WittCoordinateLift (g + r)
  c₀ : ConjugatePeriodLattice M T
  e : X → analytic_index_space r → ℤ
  𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M
  W : FiniteRelationWitnesses g M → is_admissible_sequence g M
  a : α → k
  ζ : k
  u : FiniteRelationWitnesses g M → k
  x : ConjugatePeriodLattice M T × (is_admissible_complex_matrix g r M ⊕ X) → k
  A : analytic_index_space r → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k
  reduction_of_canonical_height_hypotheses : ValuationSubring ℂ → Prop
namespace BoundedCoefficientFamily
variable {k : Equ_100} {X α : Type} [Fintype X] [Fintype α] (D : BoundedCoefficientFamily g r M k X α)
abbrev field_absolute_value := ConjugatePeriodLattice M D.T × (is_admissible_complex_matrix g r M ⊕ X)
abbrev Φ := ConjugatePeriodLattice M D.T × X
def extended_coordinate_values : α ⊕ Option (Fin 4 × FiniteRelationWitnesses g M) → k := Sum.elim D.a (augmented_inverse_family D.ζ D.u 0 0)
def characteristic_locus (v : D.field_absolute_value → k) (p : is_admissible_complex_matrix g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def admissible_weight_valuation_bound_1 (v : D.field_absolute_value → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def gaussian_twist_jet (δ : D.field_absolute_value → k) (φ : D.Φ → k) (c : ConjugatePeriodLattice M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (augmented_inverse_family D.ζ D.u (fun b => D.characteristic_locus δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def automorphy_factor_submodule (v : D.field_absolute_value → k) (Δ : WittCoordinateLift (g + r)) : Prop := Δ.IsSymm ∧ local_component_lifting Δ = 0 ∧ ∀ c : ConjugatePeriodLattice M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (c.1 p.1) (nonpos_of_binary_coordinates D.T p.1) (nonpos_of_binary_coordinates Δ p.1) p.2) ∧
  ∀ χ, (D.admissible_weight_valuation_bound_1 v (c, χ) : ℂ) = ∑ o, D.e χ o * galois_double_theta_translate M D.T Δ (c.1 o) o 0 0
def period_witness_condition (v : AbsoluteValue k ℝ) (c : ConjugatePeriodLattice M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure AffineRelationSystem (N : ℕ) : Prop where
  exi_138 : ContainsSpecialLinear_1 N
  card : 2 * Fintype.card D.field_absolute_value + Fintype.card (α ⊕ differential_function_condition g r M X) ≤ N
  mem : D.T ∈ theta_coordinate_value_pow_four_transform g r
  ζ : (D.ζ : ℂ) = galois_equivariant_correspondence_growth.dou_100 M
  u : ∀ c, (D.u c : ℂ) = tangent_minor_cross_identity M (D.c₀.1 none) (local_component_lifting D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = adjoin_image_eq_top_of_base_change c.1 D.e D.T j
  tendsto_diagonal_of_uniform : GradedVanishingFiltration (local_component_lifting D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, rational_coefficient_bound N (D.W c) ∧ ∀ a b, rational_coefficient_bound N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (InvolutionPreservingRepresentation r)) (b : InvolutionPreservingRepresentation r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 o) (nonpos_of_binary_coordinates D.T o) w c
  tan : indexed_period_witness_condition N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, coordinate_subspace_1 v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.period_witness_condition v c →
    ∃ A : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * deriv_div_sub_of_eigenvectors M (local_component_lifting D.T) (c.1 o) (nonpos_of_binary_coordinates D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.period_witness_condition v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.reduction_of_canonical_height_hypotheses O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : WittCoordinateLift (g + r)) (S : WittCoordinateLift r), Δ.IsSymm → local_component_lifting Δ = 0 → S.IsSymm →
    (∀ f, WeightedIrreducibilityBounds N f → aeval (Sum.elim (block_mem_lie_algebra_iff D.a) (adjoin_image_eq_top_of_base_change D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (block_mem_lie_algebra_iff D.a) (adjoin_image_eq_top_of_base_change D.c₀.1 D.e (analytic_at_orbit_coordinates D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change D.c₀.1 D.e (analytic_at_orbit_coordinates D.T Δ S s) j = adjoin_image_eq_top_of_base_change D.c₀.1 D.e D.T j
end BoundedCoefficientFamily
def power_series_evaluation_condition (P : ∀ {g r M : ℕ} {k : Equ_100} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    BoundedCoefficientFamily g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : Equ_100) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : BoundedCoefficientFamily g r M k X α) N (κ : γ → k), D.AffineRelationSystem N → Set.range D.extended_coordinate_values ⊆ Set.range κ → P D N κ
def number_field_absolute_value_condition_6 : Prop := power_series_evaluation_condition fun D N κ => ∀ X Y, N ≤ X → RationalBoxApproximation X Y (Sum.elim κ D.x) → ∀ v ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ D.x, ∃ Δ, D.automorphy_factor_submodule v Δ
def absolute_value_comparison_condition_5 : Prop := power_series_evaluation_condition fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ bounded_evaluation_span Y κ D.x → D.automorphy_factor_submodule δ Δ → Set.range κ ∪ Set.range (D.characteristic_locus δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.field_absolute_value → k) φ ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 9 Y) κ' (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) →
    (fun j : D.field_absolute_value => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ bounded_evaluation_span Y κ D.x
def absolute_value_height_condition_3 : Prop := power_series_evaluation_condition fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.automorphy_factor_submodule δ Δ → Set.range (D.characteristic_locus δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 9 N) κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) → ∃ S : WittCoordinateLift r, S.IsSymm ∧ ∀ c χ, (D.gaussian_twist_jet δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (valuation_bound_mapped_linear_sum M (local_component_lifting D.T) (D.c₀.1 none) 0 (nonpos_of_binary_coordinates Δ o) + 2 * Real.pi * I * (2 * eventually_bounded_family_relation_of_mem_adjoin S o))
def number_field_polynomial_height_condition_6 : Prop := power_series_evaluation_condition fun D N κ => ∀ X Y δ Δ φ, exists_ring_maps_with_nilpotent_images 9 N ≤ X → RationalBoxApproximation X Y (Sum.elim κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ))) → D.automorphy_factor_submodule δ Δ →
  Set.range (D.characteristic_locus δ) ∪ Set.range (D.gaussian_twist_jet δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ (Sum.elim D.x (D.admissible_weight_valuation_bound_1 δ)) → δ = 0
def BoundedCoefficientFamily.GaloisRigidEquations {k : Equ_100} {X α : Type} (D : BoundedCoefficientFamily g r M k X α) {ρ : ℕ} (d : Fin ρ → D.field_absolute_value → k) : Prop :=
  ∃ I : Fin ρ → is_admissible_complex_matrix g r M, (Matrix.of fun j i => D.characteristic_locus (d i) (I j)) = 1
def ExtendedRiemannHypothesis_1 : Prop := power_series_evaluation_condition fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.field_absolute_value → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.automorphy_factor_submodule v Δ) → submodule_valuation_approximation_condition W D.x D.reduction_of_canonical_height_hypotheses Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.characteristic_locus δ = 0 ∧ D.gaussian_twist_jet δ 0 D.c₀ = 0 ∧ ht (D.admissible_weight_valuation_bound_1 δ) ≤ exists_ring_maps_with_nilpotent_images 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.field_absolute_value → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.GaloisRigidEquations d ∧ ht (D.characteristic_locus (d 0)) ≤ exists_ring_maps_with_nilpotent_images 9 N * Y
def stabilizer_index_and_conjugate_bounds : Prop := power_series_evaluation_condition fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.field_absolute_value ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.field_absolute_value → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.automorphy_factor_submodule (d i) Δ) → D.GaloisRigidEquations d → Set.range (D.characteristic_locus (d 0)) ⊆ Set.range κ →
  (∀ c, D.gaussian_twist_jet (d 0) (φ 0) c = D.gaussian_twist_jet (d 0) (φ 0) D.c₀) → submodule_valuation_approximation_condition W (Sum.elim D.x (D.admissible_weight_valuation_bound_1 (d 0))) D.reduction_of_canonical_height_hypotheses Y → ht κ + 1 ≤ Y →
    ht (D.gaussian_twist_jet (d 0) (φ 0) D.c₀) ≤ exists_ring_maps_with_nilpotent_images 9 N * Y
def bounded_hypersurface_condition_2 : Prop := power_series_evaluation_condition fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, DifferentialHeightData k D.reduction_of_canonical_height_hypotheses t →
  ht D.x ≤ E 3 N * (ht D.extended_coordinate_values + (field_height_constant k + t + Module.finrank ℚ k))
def polynomial_filtration_condition_2 : Prop := bounded_hypersurface_condition_2 → differential_data_point_height_bound

end differentiable_function_integral_estimate.rational_matrix_bound
