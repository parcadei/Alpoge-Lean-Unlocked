import P.BoundedLatticePairs_M83427
import P.FiniteComparisonData_M80093
import P.PairingConditionOfAbsDetLe_M61201
import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Complex NumberField Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv Ari_100 valuation_neighborhood_condition SiegelGeneratorStep)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds com_124)
open E hiding number_field_valuation_property valuation_subring_encard_bound square_corner_polynomial_hypothesis global_valuation_condition_1 absolute_value_extension_condition Ext local_number_field_bounds differentiable_lattice_condition extension_valuation_condition_2 global_valuation_of_even_theta_size extension_valuation_bound weierstrass_rational_function_3 analytic_family_algebra bounded_integral_lie_matrix_realization BoundedLatticePairs FilteredValuationUnit
open Top (is_admissible_form hypersurface_root_condition)
variable (S : DerivationEmbeddingInvariance)

def number_field_valuation_property : Prop := ∀ D, Top.is_admissible_form D → ∃ c n : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice N (u N) 1
def absolute_value_extension_condition : Prop := ∀ D₁ : IsHypersurfacePresentation, valuative_differential_condition D₁ → (¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D₁.L D₁.y₀ g m)) →
  ∃ (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), hypersurface_root_condition D (LinearMap.range ι.mulVecLin) ∧ has_valuation_pullback_bounds D ∧ bounded_presentation_embedding D₁ D ι 1 X
def valuation_subring_encard_bound : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : Pad_200 p) y γ, IntegralValuations_3.val_166 v → MatrixReduction.WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  MatrixReduction.Num_100 (S.C D) v y → (S.C D).GaloisLevelCompatibility v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → matrix_transformation_group D.n) (δ η : transform_compatible D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation η x = x) ∧ (∃ j, polynomial_ideal_point_set_condition (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 ∧ (∀ M', Ari_100 p M' → M ∣ M' → ConjugatePeriodLattice M (w M).1 (w M').1) ∧
      Eqv p M (pairing_condition_of_abs_det_le (w M).1 * δ) (pairing_condition_of_abs_det_le (γ M ^ e * (w M).1))
def square_corner_polynomial_hypothesis : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → polynomial_ideal_point_set_condition N δ → x ∈ D.X → (∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation δ y = y ↔ y = x) →
  ∃ k, (S.C D).GeneratedFunctionAlgebra k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).arithmetic_point_condition k x ((N + 2) ^ c)
def global_valuation_condition_1 : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → D.ultrafilter_bounded U y →
  D.subalgebra_compatibility U B → conjugate_orbit_condition D U → x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y → ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x → |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).GeneratedFunctionAlgebra k' x ∧ (S.C D).arithmetic_point_condition k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).GaloisLevelCompatibility σ y y u → (S.C D).GaloisLevelCompatibility σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def number_field_valuation_bounds_1 : Prop := ∀ (D : IsHypersurfacePresentation) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : complex_coordinate_condition D.n ℚ_[l]), D.ultrafilter_bounded U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : complex_coordinate_condition D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ PeriodIsogenyData D l M, (∀ a ∈ D.exists_common_valuation_denominator U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ rational_matrix_point_condition ε (complex_linear_map_of_rational α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.matrix_extension_condition_4 ∧ Lie.matrix_growth_condition_1 ∧ Lie.uniform_valuative_condition ∧ Lie.derivation_mul_period_eq_sub ∧ Lie.intermediate_field_matrix_condition_8 ∧ polynomial_support_condition_2 ∧ measure_continuity_condition_5
  complexity_select_option : absolute_value_extension_condition ∧ arithmetic_point_bound_under_hom S ∧ conjugate_period_lattice_comparison S ∧ Top.polynomial_method_hypothesis
  transcendence_basis_specialization_step : MatrixReduction.arithmetic_valuation_hypothesis_1 ∧ IntegralValuations_3.theta_presentation_condition S ∧ RankedValueSpace.theta_presentation_condition_1 S ∧ MatrixReduction.even_theta_valuation_condition_2 S ∧ MatrixReduction.even_theta_valuation_condition S ∧ number_field_valuation_property S
  w : polynomial_differentiation_condition_1.even_theta_size_condition S ∧ polynomial_differentiation_condition_1.valuation_extension_assumption ∧ polynomial_differentiation_condition_1.weight_submonoid ∧ polynomial_differentiation_condition_1.differential_valuation_condition_3
  ar : number_field_extension_condition_17 ∧ analytic_matrix_condition_17 ∧ subfield_descent_with_bounds S ∧ analytic_number_field_condition_1 S ∧ continuous_differential_condition_3 ∧ continuous_analytic_bound_1 ∧ graded_fraction_analytic_polynomial_bound ∧ number_field_valuation_bounds_1

section
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation}
def TwoPointTestFunction {n : ℕ} (u : ℕ → transform_compatible n ℤ) (g : transform_compatible n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def RationalMatrixFamilyBounds {n : ℕ} (L : IntegralLieBracket n) (g : transform_compatible n ℚ_[l]) (a : complex_coordinate_condition n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def exists_simple_lie_retract (C : D.LevelIndexedCoordinateFamily) (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) : Submodule ℚ_[l] (complex_coordinate_condition D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.matrix_sequence_congruence D, ∃ u g a, compatible_group_actions C k y u ∧ TwoPointTestFunction u g ∧ RationalMatrixFamilyBounds D.L g a ∧ b = complex_linear_map_of_rational ω *ᵥ a}
end
def number_field_valuation_condition_65 : Prop := ∀ (D : IsHypersurfacePresentation) y k U, (S.C D).GeneratedFunctionAlgebra k y → embedded_point_condition D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ exists_simple_lie_retract l (S.C D) k y

section
variable (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n))
def is_weight_form (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := f ∈ D.affine_pullback_mem ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Sig_100 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.norm_kronecker_eq_mul M ≤ Γ ∧ Γ ≤ D.norm_kronecker_eq_mul 3
def uniform_number_field_property_2 (Z : ℕ) (Ξ : Finset (complex_coordinate_condition D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((arithmeticAction_1 γ y' - y) ⬝ᵥ D.exists_exponential_summability y *ᵥ (arithmeticAction_1 γ y' - y)) < 1 → γ = 1 ∧ y' = y
def IntegralMatrixWitness (U : RootCorootAxioms D.n) (x : complex_coordinate_condition D.n ℝ) (δ : ℕ) : Prop := D.lie_subspace_compatible U x ∧ D.dyadic_quadratic_valuation_bound U x < mollify_support_and_fderiv D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.dyadic_quadratic_valuation_bound U x + 1) → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, is_weight_form D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x, ∑ i, a i * f i y = 0
def coordinate_set_bound (Ξ : Set (complex_coordinate_condition D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → RootCorootAxioms D.n) (x : Fin m → complex_coordinate_condition D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, IntegralMatrixWitness D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses (U i) (x i))
end

abbrev ThetaOrbitSeparation (D₀ D : IsHypersurfacePresentation) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : IsHypersurfacePresentation} (Γ : Subgroup (matrix_transformation_group D.n)) (M : ℕ) (A : Finset (ThetaOrbitSeparation D₀ D))
abbrev ConvexEquivariantParametrization (D₀ : IsHypersurfacePresentation) (M : ℕ) := Submonoid (transform_compatible D₀.n (ZMod (M ^ 3)))
def matrix_transform_compatible (𝒢 : ConvexEquivariantParametrization D₀ M) : Prop := ∀ γ₀ ∈ D₀.norm_kronecker_eq_mul 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * pairing_condition_of_abs_det_le γ₀.1 = pairing_condition_of_abs_det_le γ.1 * β
def valuation_size_condition (n : ℕ) (X : ℝ) : Prop := valuative_differential_condition D ∧ D.n ≤ n ∧ Sig_100 D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : ThetaOrbitSeparation D₀ D) (Y : ℕ), bounded_presentation_embedding D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, bounded_presentation_embedding D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.matrix_sequence_congruence D₀, ∃ ω' ∈ W.matrix_sequence_congruence D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, matrix_sequence_congruence D ⊤ z ∧ v = pairing_condition_of_abs_det_le z *ᵥ α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}
def CentralFixedElement (𝒢 : ConvexEquivariantParametrization D₀ M) (k : Equ_100) (X : ℝ) (y : complex_coordinate_condition D₀.n ℝ) : Prop := (S.C D₀).GeneratedFunctionAlgebra k y ∧ (S.C D₀).arithmetic_point_condition k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, compatible_group_actions (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def exists_large_orbit_image_subset (p p' E Z R : ℕ) (x : complex_coordinate_condition D₀.n ℝ) : Prop := ∀ g : ThetaOrbitSeparation D₀ D → transform_compatible D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ polynomial_ideal_point_set_condition (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ uniform_number_field_property_2 D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = aeval_eq_zero_iff_of_prime_relation (α * g α) x
end
def number_field_valuation_condition_101 : Prop := ∀ D₀, has_valuation_pullback_bounds D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (ThetaOrbitSeparation D₀ D)) 𝒢 k x y x' p p' (v : Pad_200 p) (v' : Pad_200 p')
  (E Z δ R : ℕ), valuation_size_condition Γ M A n X → matrix_transform_compatible Γ M A 𝒢 → CentralFixedElement S M 𝒢 k X x → CentralFixedElement S M 𝒢 k X y → CentralFixedElement S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → SiegelGeneratorStep (S.C D₀) v E (M ^ 3) x y → SiegelGeneratorStep (S.C D₀) v' E (M ^ 3) y x' →
  coordinate_set_bound D Γ {b | ∃ α ∈ A, b = aeval_eq_zero_iff_of_prime_relation α x} δ → exists_large_orbit_image_subset Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def satisfies_polynomial_system_1 {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : IsHypersurfacePresentation)
def map_aeval_eq_zero_of_ker_le (U : RootCorootAxioms D.n) : RootCorootAxioms D.n := Submodule.span ℚ {b | ∃ ω ∈ W.matrix_sequence_congruence D, ∃ a ∈ U, b = ω *ᵥ a}
def scaled_matrix_product_expansion (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) : RootCorootAxioms D.n := D.exists_common_valuation_denominator U ⊓ LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin
structure BoundedCentralizerWitness (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (B : ℕ) : Prop where
  eventually_common_zero_condition : embedded_point_condition D U y ∧ ∃ N ≤ B, D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) N
  block_perturbation_estimate : ComplexVectorPairData D (D.exists_common_valuation_denominator U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ scaled_matrix_product_expansion D U t, ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def padic_presentation_condition (U : RootCorootAxioms D.n) (e : transform_compatible D.n ℂ) : Prop := e * e = e ∧ eᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ∧ ∀ a ∈ map_aeval_eq_zero_of_ker_le D U, ∀ b ∈ V, com_124 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure Gal_100 (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (E : ℕ) (x : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (δ : transform_compatible D.n ℚ) : Prop where
  tor : D.SmallRangeSequence 𝔱 x ∧ D.exists_common_valuation_denominator 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, polynomial_ideal_point_set_condition N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (map_aeval_eq_zero_of_ker_le D U) y ∧ 𝔱 ≤ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t
def root_algebra_compatibility (K : Equ_100) (e : transform_compatible D.n ℂ) (𝔱 : RootCorootAxioms D.n) : Prop := ∀ ν ∈ exists_uniform_bound_of_small_sq_integral 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def SubmoduleLimitModel {G : Type} [Group G] (ρ : G → ℕ → transform_compatible D.n ℤ) : Prop := ∀ g, ConjugatePeriodLattice 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → ConjugatePeriodLattice N' (ρ g N') (ρ g N)) ∧ (∀ h, ConjugatePeriodLattice N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, ConjugatePeriodLattice N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, matrix_sequence_congruence D ⊤ z → ConjugatePeriodLattice N (ρ g N * z) (z * ρ g N)
end
def admissible_matrix_sequence {n : ℕ} (V : RootCorootAxioms n) (u : ℕ → transform_compatible n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : IsHypersurfacePresentation} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure LieFactorIsomorphism (U : RootCorootAxioms D.n) (U' : RootCorootAxioms D'.n) (β : ThetaOrbitSeparation D D') (e : transform_compatible D.n ℂ) (e' : transform_compatible D'.n ℂ) : Prop where
  fac : padic_presentation_condition D U e ∧ padic_presentation_condition D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ψ *ᵥ a = e' *ᵥ com_124 β *ᵥ a
def MonodromySubspaceConditions (p E : ℕ) (δ : transform_compatible D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {com_124 δ}, π * π = π →
  ∀ a, satisfies_polynomial_system_1 (ψ *ᵥ a) → satisfies_polynomial_system_1 (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def chart_valuation_level_condition (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, satisfies_polynomial_system_1 ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def uniform_hypersurface_condition (Q : ℕ → ∀ {D D' : IsHypersurfacePresentation}, Matrix (Fin D'.n) (Fin D.n) ℂ → transform_compatible D.n ℂ → complex_coordinate_condition D.n ℝ → RootCorootAxioms D.n → complex_coordinate_condition D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' h_arg_12012, hypersurface_root_condition D U₀ → has_valuation_pullback_bounds D → hypersurface_root_condition D' h_arg_12012 → ∃ c : ℕ, ∀ y ∈ derivation_residue_set U₀, ∀ y' ∈ derivation_residue_set h_arg_12012, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → (S.C D').GeneratedFunctionAlgebra k y' → (S.C D').arithmetic_point_condition k y' η → BoundedCentralizerWitness D y U t B → embedded_point_condition D' U' y' →
    (∃ N ≤ B, D'.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D' U') N) → LieFactorIsomorphism ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u →
      (S.C D').GaloisLevelCompatibility σ y' y' u' → fib_100.root_coroot_transform_condition u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def modular_divisibility : Prop := uniform_hypersurface_condition S fun c _ _ ψ _ _ _ _ X => ∃ N, chart_valuation_level_condition ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def intertwining_and_projection_identities : Prop := ∀ f : ℕ, uniform_hypersurface_condition S fun c D _ ψ e y U t X => ∀ (K : Equ_100) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : Pad_200 p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, Ari_100 p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ Gal_100 D y U t E x 𝔱 δ ∧ MonodromySubspaceConditions ψ p E δ ∧ root_algebra_compatibility D K e 𝔱 ∧
      SiegelGeneratorStep (S.C D) v E M x y ∧ SiegelGeneratorStep (S.C D) v E M y x
def bounded_hypersurface_condition_2 : Prop := ∀ D D' : IsHypersurfacePresentation, has_valuation_pullback_bounds D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  BoundedCentralizerWitness D y U t B → embedded_point_condition D' U' y' → (∃ N ≤ B, D'.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D' U') N) → LieFactorIsomorphism ψ U U' β e e' → ∃ (K : Equ_100) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → Gal_100 D y U t E x 𝔱 δ → MonodromySubspaceConditions ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' h_arg_1795 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → Gal_100 D y U t E x' h_arg_1795 δ' →
    MonodromySubspaceConditions ψ p' E δ' → root_algebra_compatibility D K e h_arg_1795 → IsLeast {N | chart_valuation_level_condition ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : IsHypersurfacePresentation) (Γ : _) (M : ℕ) (A : Finset (ThetaOrbitSeparation D D₁)) (𝒢 : _) (Y d R : ℕ), valuation_size_condition Γ M A n Y ∧ matrix_transform_compatible Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ coordinate_set_bound D₁ Γ {b | ∃ α ∈ A, b = aeval_eq_zero_iff_of_prime_relation α x} d ∧ exists_large_orbit_image_subset Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', SubmoduleLimitModel D (G := G) ρ → ((∀ g, admissible_matrix_sequence 𝔱 (ρ g)) ∨ (∀ g, admissible_matrix_sequence h_arg_1795 (ρ g)) ∨ (SubmoduleLimitModel D' ρ' ∧
          ∀ g, FinitePrefixPermutation (ρ g) U U ∧ admissible_matrix_sequence (scaled_matrix_product_expansion D U t) (ρ g) ∧ fib_100.root_coroot_transform_condition (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def maximal_valuation_difference : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → ∃ c : ℕ, ∀ y ∈ derivation_residue_set U₀, ∀ k η U, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → embedded_point_condition D U y →
  ∃ N, D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def linearized_chart_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) U y, embedded_point_condition D U y → conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U) ∧ ∀ e V x 𝔱, padic_presentation_condition D U e → D.SmallRangeSequence V y → (∀ a ∈ V, ∀ b ∈ map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D U) →
  x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y → D.SmallRangeSequence 𝔱 x → D.exists_common_valuation_denominator 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ exists_uniform_bound_of_small_sq_integral 𝔱) ∧ ∃ (ε : transform_compatible D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (com_124 '' W.matrix_sequence_congruence D) ∧ (∀ ω ∈ W.matrix_sequence_congruence D, ∃ z : ℂ, ε * com_124 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • block_mem_lie_algebra_iff x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ exists_uniform_bound_of_small_sq_integral 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ exists_uniform_bound_of_small_sq_integral 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (exists_uniform_bound_of_small_sq_integral 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((exists_uniform_bound_of_small_sq_integral 𝔱).map ε.mulVecLin) ≤ 7))

def local_number_field_bounds : Prop := Ext S → valuation_subring_encard_bound S
def number_field_valuation_of_ext : Prop := Ext S → linearized_chart_valuation_condition
def global_valuation_of_even_theta_size : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → global_valuation_condition_1 S
def polynomial_hypothesis_of_group_and_derivative : Prop := global_valuation_condition_1 S → square_corner_polynomial_hypothesis S
def valuation_height_condition_2 : Prop := Ext S → square_corner_polynomial_hypothesis S → linearized_chart_valuation_condition → number_field_valuation_condition_65 S
def finite_variable_polynomial_coefficient_condition : Prop := Ext S → valuation_subring_encard_bound S → number_field_valuation_condition_65 S → linearized_chart_valuation_condition → maximal_valuation_difference S
def integral_differential_of_valuation_hypotheses : Prop := Ext S → valuation_subring_encard_bound S → number_field_valuation_condition_65 S → linearized_chart_valuation_condition → intertwining_and_projection_identities S
def arithmetic_polynomial_hypothesis_2 : Prop := Ext S → linearized_chart_valuation_condition → bounded_hypersurface_condition_2
def local_degree_condition : Prop := Ext S → number_field_valuation_condition_101 S
def number_field_local_bound_4 : Prop := square_corner_polynomial_hypothesis S → intertwining_and_projection_identities S → bounded_hypersurface_condition_2 → number_field_valuation_condition_101 S → modular_divisibility S
def arithmetic_valuation_of_modular_divisibility : Prop := Ext S → linearized_chart_valuation_condition → global_valuation_condition_1 S → maximal_valuation_difference S → modular_divisibility S → polynomial_bound_in_finrank_and_height S
theorem valuation_result_of_extension (x : Ext S) (h1 : local_number_field_bounds S) (h2 : number_field_valuation_of_ext S) (h3 : global_valuation_of_even_theta_size S) (h4 : polynomial_hypothesis_of_group_and_derivative S) (h5 : valuation_height_condition_2 S) (abv_100 : finite_variable_polynomial_coefficient_condition S)
    (h7 : integral_differential_of_valuation_hypotheses S) (h_loc_9582 : arithmetic_polynomial_hypothesis_2 S) (h_loc_102 : local_degree_condition S) (hlo_156 : number_field_local_bound_4 S) (h_loc_5274 : arithmetic_valuation_of_modular_divisibility S) : polynomial_bound_in_finrank_and_height S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  h_loc_5274 x (h2 x) (h3 x.w.1) (abv_100 x (h1 x) r (h2 x)) (hlo_156 (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (h_loc_9582 x (h2 x)) (h_loc_102 x))
end finite_scale_index.indexed_polynomial_row
