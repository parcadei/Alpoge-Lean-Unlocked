import P.WeightedIrreducibilityBounds_M35656
import P.BoundedLatticePairs_M83427
import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix Complex
open Lie (exists_integral_commutator_expansion)
open E (Equ_100 compatible_group_actions embedded_point_condition)

structure PadicComplexValuation (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def TwoPointTestFunction {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def mem_and_fixed_by_compatible_automorphisms (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) {l : ℕ} [Fact l.Prime] (P : PadicComplexValuation l)
def adjoint_conjugate_bracket_coordinates : RootCorootAxioms D.n := D.subobject_of_weighted_submodule y ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)
def lie_residual_commutes : WeightedIrreducibilityBounds D.n ℂ := Submodule.span ℂ {z | ∃ u g x, compatible_group_actions C k y u ∧ TwoPointTestFunction u g ∧ RationalMatrixFamilyBounds g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def is_semisimple_ad_of_commuting : WeightedIrreducibilityBounds D.n ℂ := exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)) ⊓ (lie_residual_commutes C k y P ⊔ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y))
variable (U : RootCorootAxioms D.n)
def is_subalgebra_orbit_image {m : ℕ} (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ) : Prop := ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, (∀ x' ∈ exists_uniform_bound_of_small_sq_integral U, σ (exists_integral_commutator_expansion D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def padic_operator_condition (𝔢 : RootCorootAxioms D.n) : Prop := embedded_point_condition D 𝔢 y ∧ D.ultrafilter_bounded U y ∧ 𝔢 ⊔ U = D.aev_100 (D.subobject_of_weighted_submodule y) ∧ 𝔢 ≤ D.exists_common_valuation_denominator U ∧
  ∃ (m : ℕ) (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ ∧ Set.InjOn σ (exists_uniform_bound_of_small_sq_integral U)
variable {g : ℕ} (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : complex_coordinate_condition D.n R) : SiegelGeometry.upper_half_plane_relation g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure PeriodIsogenyData (τ : SiegelGeometry.WittCoordinateLift g) (i : SiegelGeometry.upper_half_plane_relation g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ SiegelGeometry.PlaceSpecialization i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x))) p = 0
  complex_of_rooted_direction_system : ∀ a ∈ derivation_residue_set U, y - a ∈ derivation_residue_set (D.exists_common_valuation_denominator U) → SiegelGeometry.complex_of_rooted_direction_system τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, SiegelGeometry.toR i}
def valuation_relation_condition (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), mem_and_fixed_by_compatible_automorphisms r a
def FiltrationPairAgreement (u : ℕ → transform_compatible D.n ℤ) (v : ℕ → SiegelGeometry.upper_half_plane_relation g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : SiegelGeometry.upper_half_plane_relation g ℤ),
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → SiegelGeometry.exists_derivation_over_algebraic_extension A = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) →
    SiegelGeometry.exists_derivation_over_algebraic_extension B = (d : ℚ) • ρ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) → SiegelGeometry.congruent_at_prime N (v N * A) (B * v N)
end
variable (S : DerivationEmbeddingInvariance)
def embedding_family_condition (Q : ∀ (D : IsHypersurfacePresentation) (_ : complex_coordinate_condition D.n ℝ) (_ : Equ_100) (l : ℕ) [Fact l.Prime], PadicComplexValuation l → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) y k (l : ℕ) [Fact l.Prime] (P : PadicComplexValuation l), (S.C D).GeneratedFunctionAlgebra k y → Q D y k l P
def WittCoordinateLift (Q : ∀ D : IsHypersurfacePresentation, complex_coordinate_condition D.n ℝ → Equ_100 → ℝ → Prop) : Prop := ∀ D U₀, Top.hypersurface_root_condition D U₀ → ∃ c : ℕ, ∀ y ∈ derivation_residue_set U₀, ∀ k η,
  (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def weighted_coordinate_condition {D : IsHypersurfacePresentation} (y : complex_coordinate_condition D.n ℝ) (V : WeightedIrreducibilityBounds D.n ℂ) : Prop := V ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → complex_coordinate_condition D.n ℂ)
  (ω : Fin s → complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), exists_integral_commutator_expansion D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊓ (V ⊔ exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ∑ i, m i * ω i z = 0

def even_theta_relations_condition : Prop := embedding_family_condition S fun D y k _ _ P => Top.is_admissible_form D → D.complex_matrix_function_condition y → weighted_coordinate_condition y (lie_residual_commutes (S.C D) k y P)

def valuation_conditions_comap_iff : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (PadicComplexValuation l) ∧ ∀ (P : PadicComplexValuation l) (τ : ℂ ≃+* ℂ), ∃ v : multivariate_polynomial_analytic_hypothesis.Pad_200 l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def analytic_matrix_condition_2 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, padic_operator_condition y U 𝔢) ∧ D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) ∧
  exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ Submodule.span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, padic_operator_condition y U 𝔢 → satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral 𝔢) ∧ satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral U) ∧
    ∀ N N' N'', D.subalgebra_compatibility (adjoint_conjugate_bracket_coordinates y) N → D.subalgebra_compatibility 𝔢 N' → D.subalgebra_compatibility U N'' → D.BoundedCoefficientFamily y (N * N' * N'')
def prime_valuation_condition_2 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y U 𝔢, padic_operator_condition (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : SiegelGeometry.WittCoordinateLift g), ∃ i r, PeriodIsogenyData y U ρ τ i ∧ valuation_relation_condition U ρ r
def Over {g : ℕ} (k : Equ_100) (τ : SiegelGeometry.WittCoordinateLift g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ v
def number_field_valuation_criterion : Prop := ∀ g, ∃ c : ℕ, ∀ (k : Equ_100) (τ : SiegelGeometry.WittCoordinateLift g) (𝔩 : SiegelGeometry.Lie g), Over k τ → SiegelGeometry.ultrafilter_bounded 𝔩 τ → 𝔩 ≤ SiegelGeometry.subobject_of_weighted_submodule τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ SiegelGeometry.subalgebra_compatibility (𝔩 : Set (SiegelGeometry.upper_half_plane_relation g ℚ)) b ∧ ∀ A, SiegelGeometry.exists_derivation_over_algebraic_extension A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SiegelGeometry.GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ w = v N},
      SiegelGeometry.congruent_at_prime N (b • A) B
def galois_compatible_lift_condition : Prop := ∀ (D : IsHypersurfacePresentation) g, ∃ c : ℕ, ∀ y k U N ρ (τ : SiegelGeometry.WittCoordinateLift g) i r, (S.C D).GeneratedFunctionAlgebra k y → PeriodIsogenyData y U ρ τ i → valuation_relation_condition U ρ r → D.subalgebra_compatibility U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : SiegelGeometry.WittCoordinateLift g'), ∃ i', ∃ k' : Equ_100, PeriodIsogenyData y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ A, SiegelGeometry.exists_derivation_over_algebraic_extension A = (c.factorial : ℚ) • ρ' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).GaloisLevelCompatibility σ y y u → ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ' τ' v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 ∧ FiltrationPairAgreement U ρ' u v
def prime_valuation_condition : Prop := embedding_family_condition S fun D y k _ _ P => weighted_coordinate_condition y (lie_residual_commutes (S.C D) k y P) ∧ Lie.Sub D.L (lie_residual_commutes (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → lie_residual_commutes (S.C D) k' y P = lie_residual_commutes (S.C D) k y P
def product_locus_dimension_bound_1 : Prop := embedding_family_condition S fun D y k _ _ P => ∀ U 𝔢, padic_operator_condition y U 𝔢 → let 𝔰 := is_semisimple_ad_of_commuting (S.C D) k y P
  satisfies_spectral_condition D.L 𝔰 ∧ 𝔰 ≤ lie_residual_commutes (S.C D) k y P ∧ (∀ a, com_120 D.L a (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊔ exists_uniform_bound_of_small_sq_integral 𝔢 ⊔ 𝔰) → com_120 D.L a (exists_uniform_bound_of_small_sq_integral U)) ∧
    ∀ m (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(exists_uniform_bound_of_small_sq_integral U ⊓ (𝔰 ⊔ exists_uniform_bound_of_small_sq_integral 𝔢)))
def rational_box_arithmetic_condition : Prop := WittCoordinateLift S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ mem_and_fixed_by_compatible_automorphisms b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : PadicComplexValuation l), l ≠ p → ∃ e,
    Gal_100 D.L P.O b (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (is_semisimple_ad_of_commuting (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def power_series_valuation_hypothesis : Prop := WittCoordinateLift S fun _ y _ X => ∀ U 𝔢 g ρ (τ : SiegelGeometry.WittCoordinateLift g), padic_operator_condition y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, valuation_relation_condition U ρ r ∧ (r : ℝ) ≤ X
def valuation_subring_encard_bound : Prop := WittCoordinateLift S fun D y _ X => ∃ N, D.subalgebra_compatibility (adjoint_conjugate_bracket_coordinates y) N ∧ (N : ℝ) ≤ X
def differential_integrality_condition_2 : Prop := WittCoordinateLift S fun D y _ X => ∀ U 𝔢, padic_operator_condition y U 𝔢 → ∃ N, D.subalgebra_compatibility U N ∧ (N : ℝ) ≤ X

def prime_valuation_of_polynomial_derivative : Prop := polynomial_valuation_condition_2 → polynomial_derivative_condition_5 → coefficient_family_field_extension_condition → fib_100.polynomial_analyticity_condition_1 → galois_compatible_lift_condition S
def prime_valuation_of_even_theta : Prop := polynomial_relation_condition_18 → unlikely_intersection_height_bound_3 → galois_level_hom_compatibility → polynomial_family_property_1 → fib_100.polynomial_analyticity_condition_1 → Top.absolute_value_extension_condition → even_theta_relations_condition S → prime_valuation_condition S
def product_dimension_of_stabilizer_lift : Prop := polynomial_valuation_condition_2 → polynomial_valuation_condition_51 → differential_locus_condition → polynomial_relation_condition_18 → valuation_conditions_comap_iff → analytic_matrix_condition_2 → prime_valuation_condition_2 → number_field_valuation_criterion → coefficient_family_field_extension_condition → fib_100.graded_fraction_analytic_growth_condition → MatrixReduction.even_theta_valuation_condition_2 S → E.weierstrass_rational_function_3 S → galois_compatible_lift_condition S →
  prime_valuation_condition S → product_locus_dimension_bound_1 S
def arithmetic_geometry_of_analytic_extensions : Prop := polynomial_relation_condition_18 → E.analytic_matrix_condition_17 → E.padic_matrix_nonvanishing_on_coset → MatrixReduction.arithmetic_valuation_hypothesis_1 → E.number_field_valuation_property S → E.subfield_descent_with_bounds S → E.analytic_number_field_condition_1 S → E.valuation_subring_encard_bound S → analytic_matrix_condition_2 → prime_valuation_condition S → product_locus_dimension_bound_1 S → rational_box_arithmetic_condition S
def valuation_condition_of_tower_and_prime : Prop := polynomial_valuation_condition_2 → valuation_conditions_comap_iff → product_locus_dimension_bound_1 S → rational_box_arithmetic_condition S → power_series_valuation_hypothesis S
def local_number_field_bounds : Prop := valuation_conditions_comap_iff → analytic_matrix_condition_2 → rational_box_arithmetic_condition S → valuation_subring_encard_bound S
def integral_derivative_property : Prop := valuation_conditions_comap_iff → analytic_matrix_condition_2 → prime_valuation_condition_2 → number_field_valuation_criterion → signed_level_compact_cover_criterion → fib_100.polynomial_analyticity_condition_1 → E.polynomial_bound_in_finrank_and_height S → galois_compatible_lift_condition S → product_locus_dimension_bound_1 S → rational_box_arithmetic_condition S → power_series_valuation_hypothesis S → differential_integrality_condition_2 S
def theta_system_admissibility_criterion : Prop := analytic_matrix_condition_2 → E.polynomial_bound_in_finrank_and_height S → valuation_subring_encard_bound S → differential_integrality_condition_2 S → Top.even_theta_relation_condition_3 S

end finite_scale_index.BinaryPolynomial_1
