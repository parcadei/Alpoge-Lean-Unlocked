import P.PadicComplexValuation_M53575
import P.PadicComplexValuation_M55511
import P.ExistsBoundedAnnihilatorOfAeval_M17741

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix NumberField Module
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation WeightedIrreducibilityBounds ZeroFreePolydisc EquivariantProjection)
open polynomial_differentiation_condition_1 (com_124 has_valuation_pullback_bounds)
open finite_scale_index.Top (is_admissible_form hypersurface_root_condition)
variable (S : DerivationEmbeddingInvariance)

abbrev InvariantTensorStabilizer := RingAut ℂ
abbrev BoundedAnalyticChart (k : Equ_100) : Subgroup InvariantTensorStabilizer := fixingSubgroup InvariantTensorStabilizer (k : Set ℂ)
def subgroup_domain_condition_1 (N : Subgroup InvariantTensorStabilizer) : Prop := ∃ k : Equ_100, FiniteDimensional ℚ k ∧ BoundedAnalyticChart k ≤ N
def mem_and_fixed_by_compatible_automorphisms (r : ℕ) (N : Subgroup InvariantTensorStabilizer) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  SiegelGeometry.weighted_degree_sequence_condition.preserves_tagged_data O σ → σ ∈ N
def absolute_value_bound_statement : Prop := ∃ c : ℕ, ∀ (N : Subgroup InvariantTensorStabilizer) (τ : InvariantTensorStabilizer) (r : ℕ) (𝓑 : Finset ℕ), subgroup_domain_condition_1 N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → mem_and_fixed_by_compatible_automorphisms r N →
  ∃ (p : ℕ) (v : Pad_200 p), IntegralValuations_3.val_166 v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def chart_index_and_discriminant_condition : Prop := ∀ (k : Equ_100) [NumberField k], (BoundedAnalyticChart k).index = finrank ℚ k ∧ mem_and_fixed_by_compatible_automorphisms (discr k).natAbs (BoundedAnalyticChart k)
def local_valuation_condition_12 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : Pad_200 l) (F : Equ_100) [NumberField F], ∃ v : PadicComplexValuation l, (∃ τ, v.DirectSumDecomposition τ ∧ finitary_prime_condition.characters_agree_on_domain F τ w.σ) ∧
  (w.σ ∈ BoundedAnalyticChart F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.DirectSumDecomposition τ ∧ τ u = ζ * u)
def prime_field_principle : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def transform_valuation_condition {n : ℕ} (g : transform_compatible n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def number_field_prime_condition : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : transform_compatible n ℚ_[l]), recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → transform_valuation_condition (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l) (g : transform_compatible n ℂ), SeparatingLevelCoordinates v.toVal (v.ν l ^ 2) (g - 1) → transform_valuation_condition g) ∧
  ∀ (g : transform_compatible n ℂ) (m : ℕ), IsUnit g → transform_valuation_condition g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def kernel_generator_valuation_condition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure PrimeAnalyticFamily {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], BoundedAnalyticChart k →* transform_compatible D.n ℚ_[l]
  ex : ∀ σ : BoundedAnalyticChart k, ∃ u, C.GaloisLevelCompatibility σ.1 y y u
  lim : ∀ (σ : BoundedAnalyticChart k) u, C.GaloisLevelCompatibility σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], local_bracket_compatibility D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    recursive_degree_bound_1 ‖(N : ℚ_[l])‖ (ϱ l σ - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (u N)))
  exists_finite_valuation_neighborhood : ∀ N : ℕ, 0 < N → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧ ∀ σ ∈ BoundedAnalyticChart k', ∃ u, C.GaloisLevelCompatibility σ y y u ∧ ConjugatePeriodLattice N (u N) 1
def number_field_data_nonempty : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y, C.GeneratedFunctionAlgebra k y → Nonempty (PrimeAnalyticFamily C k y)
def integral_field_realization_norm_of_coords {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : transform_compatible n ℂ) (g : transform_compatible n ℚ_[l]) : ℕ := matrix_complexity (ε * g.map i + (1 - ε))
def hypersurface_bound_of_jacobian (D : IsHypersurfacePresentation) (s : transform_compatible D.n ℂ) : Subalgebra ℂ (transform_compatible D.n ℂ) := Algebra.adjoin ℂ (insert s (com_124 '' W.matrix_sequence_congruence D))
def BoundedProductRing (D : IsHypersurfacePresentation) (V : RootCorootAxioms D.n) (a : complex_coordinate_condition D.n ℂ) : Prop := a ∈ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ hypersurface_bound_of_jacobian D (ad D.L ℂ a)
def valuative_subalgebra_condition {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (transform_compatible n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → SeparatingLevelCoordinates v 1 ((d : ℂ) • π)
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} (R : PrimeAnalyticFamily C k y)
def PrimeAnalyticFamily.PeriodGrowthBounds (N : ℕ) (σ τ : BoundedAnalyticChart k) : Prop := ∀ (l : ℕ) [Fact l.Prime], recursive_degree_bound_1 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def PrimeAnalyticFamily.Top (i : ℚ_[3] →+* ℂ) (σ : BoundedAnalyticChart k) : Prop := R.PeriodGrowthBounds 9 σ 1 ∧ ∀ ε, satisfies_hypersurface_equations D ε → ∀ τ, R.PeriodGrowthBounds 9 τ 1 → integral_field_realization_norm_of_coords i ε (R.ϱ 3 τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ 3 σ)
def PrimeAnalyticFamily.ControlledMovingFrame (σ : BoundedAnalyticChart k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l) a, l ≠ p → RationalMatrixFamilyBounds D.L (R.ϱ l σ) a →
  valuative_subalgebra_condition v.toVal d (hypersurface_bound_of_jacobian D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, embedded_point_condition D U y → BoundedProductRing D (map_aeval_eq_zero_of_ker_le D U) (v.κ ∘ a)
end
def kernel_generator_valuation_condition_1 : Prop := ∀ D D', is_admissible_form D → is_admissible_form D' → ∃ c : ℕ, ∀ y y' k η (R : PrimeAnalyticFamily (S.C D) k y) (R' : PrimeAnalyticFamily (S.C D') k y') i (N r : ℕ) (s : BoundedAnalyticChart k),
  (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → (S.C D').GeneratedFunctionAlgebra k y' → (S.C D').arithmetic_point_condition k y' η → 0 < N → 0 < r → mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k) →
  R.PeriodGrowthBounds 9 s 1 → R'.PeriodGrowthBounds 9 s 1 → ∃ (p : ℕ) (v : Pad_200 p) (σ : BoundedAnalyticChart k), IntegralValuations_3.val_166 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.PeriodGrowthBounds N σ s ∧ R'.PeriodGrowthBounds N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def EventuallyRingHom {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → matrix_transformation_group n) (W : transform_compatible n ℚ_[l]) : Prop := ∀ M, Ari_100 p M → recursive_degree_bound_1 ‖(M : ℚ_[l])‖ (W - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w M).1))
def frobenius_intertwining_matrix_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y (R : PrimeAnalyticFamily C k y) (σ : BoundedAnalyticChart k) p (v : Pad_200 p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.GaloisLevelCompatibility σ.1 y y γ → MatrixReduction.ProjectiveBoxChart C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, EventuallyRingHom p w W ∧ local_bracket_compatibility D.L W ∧ ParameterIdentities D W ∧
    W * complex_linear_map_of_rational δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ coordinate_lift_mul_vec a = W *ᵥ coordinate_lift_mul_vec a
def integer_kernel_valuation_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : transform_compatible D.n ℚ) (N N' q : ℕ), SurjectiveParabolicLieEndomorphism D.L η → exists_positive_trace_ratio η * ad D.L ℝ x = ad D.L ℝ x * exists_positive_trace_ratio η →
  (∀ ω ∈ W.matrix_sequence_congruence D, η * ω = ω * η) → polynomial_ideal_point_set_condition (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → valuative_subalgebra_condition v d (hypersurface_bound_of_jacobian D (com_124 η))
def valuation_condition_over_number_fields_1 : Prop := ∀ D : IsHypersurfacePresentation, (∀ 𝔱 δ, D.exists_common_valuation_denominator 𝔱 = 𝔱 → Lie.ProductFieldAutomorphism D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.matrix_sequence_congruence D, δ * ω = ω * δ) ∧
  ∃ s : Finset (transform_compatible D.n ℂ), (∀ ε, ε ∈ s ↔ satisfies_hypersurface_equations D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (com_124 '' W.matrix_sequence_congruence D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def nonempty_equivariant_projection_of_commuting : Prop := ∀ n (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : polynomial_base n K), (homogeneous_system_of_integral_extension L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → exists_spanning_field_generators L T ≤ T → Nonempty (EquivariantProjection L T)
def bounded_product_of_adjoint_comparison : Prop := ∀ (D : IsHypersurfacePresentation) U y a, D.ultrafilter_bounded (map_aeval_eq_zero_of_ker_le D U) y → a ∈ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, satisfies_hypersurface_equations D ε → ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), matrix_complexity (ε * ad D.L ℂ (a + b)) ≤ matrix_complexity (ε * ad D.L ℂ a)) → BoundedProductRing D (map_aeval_eq_zero_of_ker_le D U) a
def algebraic_ratio_approximation : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.ultrafilter_bounded U y → D.ultrafilter_bounded (map_aeval_eq_zero_of_ker_le D U) y ∧ D.exists_common_valuation_denominator (map_aeval_eq_zero_of_ker_le D U) = D.exists_common_valuation_denominator U ∧ ∀ e, padic_presentation_condition D U e → WeightedIrreducibilityBounds D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.matrix_sequence_congruence D, ∃ z : ℂ, e * com_124 ω = z • e) ∧ (exists_uniform_bound_of_small_sq_integral U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, (∀ a ∈ map_aeval_eq_zero_of_ker_le D U, pairing_condition_of_abs_det_le γ.1 *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D U) → com_124 (pairing_condition_of_abs_det_le γ.1) * e = e * com_124 (pairing_condition_of_abs_det_le γ.1)
def number_field_valuation_bound_9 : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → ∀ y ∈ derivation_residue_set U₀, ∀ k η (R : PrimeAnalyticFamily (S.C D) k y) i σ, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l) ε τ, satisfies_hypersurface_equations D ε → R.PeriodGrowthBounds (l ^ 2) τ 1 → integral_field_realization_norm_of_coords v.κ ε (R.ϱ l τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ 3 σ)
def exists_exceptional_modulus_and_prime_power_bound : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ derivation_residue_set U₀, ∀ k η (R : PrimeAnalyticFamily (S.C D) k y),
  (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) i, IntegralValuations_3.val_166 v → v.σ = σ → ¬ p ∣ r → R.PeriodGrowthBounds N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.ControlledMovingFrame σ p d
def adjoint_centralizer_inclusions : Prop := ∀ (D : IsHypersurfacePresentation) U y a, D.ultrafilter_bounded (map_aeval_eq_zero_of_ker_le D U) y → conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U) → BoundedProductRing D (map_aeval_eq_zero_of_ker_le D U) a →
  let 𝔰 := exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator (map_aeval_eq_zero_of_ker_le D U))
def modular_matrix_condition_3 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.ultrafilter_bounded (map_aeval_eq_zero_of_ker_le D U) y → conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U) → BoundedProductRing D (map_aeval_eq_zero_of_ker_le D U) a →
  valuative_subalgebra_condition v d (hypersurface_bound_of_jacobian D (ad D.L ℂ a)) → D.HomogeneousMetricData (map_aeval_eq_zero_of_ker_le D U) N P → SeparatingLevelCoordinates v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def local_number_field_bound_1 : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (g : transform_compatible D.n ℚ_[l]) γ (t : complex_coordinate_condition D.n ℤ), (∀ j : ℕ, recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ j) (g - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ a = 0 → ad D.L ℚ_[l] (coordinate_lift_mul_vec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  MatrixReduction.EquivariantDomainMap l γ t
def product_locus_dimension_bound_1 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y U t B, BoundedCentralizerWitness D y U t B → conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U) → RankedValueSpace.GeneralPosition_1 D (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) N) ∧ D.aev_100 (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) = map_aeval_eq_zero_of_ker_le D U ∧
  ∀ x, D.SmallRangeSequence (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) x → x ∈ D.analytic_sequence_of_auxiliary_hypotheses (map_aeval_eq_zero_of_ker_le D U) y
def frobenius_family_compatibility {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) {p : ℕ} (v : Pad_200 p) (E : ℕ) (x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n)
    (𝔱 : RootCorootAxioms D.n) (δ₀ : transform_compatible D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisLevelCompatibility v.σ y y γ ∧ MatrixReduction.ProjectiveBoxChart C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  multivariate_polynomial_analytic_hypothesis.Sub p E (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) t y x γ w 𝔱
def multivariate_polynomial_valuation_condition : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → has_valuation_pullback_bounds D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ derivation_residue_set U₀, ∀ k η U t (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  BoundedCentralizerWitness D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : Equ_100), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k₁) ∧
    ∀ k' (R : PrimeAnalyticFamily (S.C D) k' y) p (v : Pad_200 p) (σ : BoundedAnalyticChart k') d, k₁ ≤ k' → IntegralValuations_3.val_166 v → v.σ = σ → ¬ p ∣ r → R.PeriodGrowthBounds N₀ σ 1 → R.ControlledMovingFrame σ p d →
      ∃ E x w 𝔱 δ₀, frobenius_family_compatibility (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def continuous_measure_bound_1 : Prop := ∀ n n' (L : IntegralLieBracket n) (L' : IntegralLieBracket n') T (_ : EquivariantProjection L T) (e : transform_compatible n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (transform_compatible n' ℂ)),
  (scaled_mul_mem_filtration L ℂ).det ≠ 0 → ZeroFreePolydisc L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → SurjectiveParabolicLieEndomorphism L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : IntegralLieBracket n) (e : transform_compatible n ℂ)
def complex_transform_condition (g : transform_compatible n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def LieEndomorphismCompatibility : Submonoid (transform_compatible n ℂ) := .closure {g | complex_transform_condition L e g ∧ transform_valuation_condition g}
variable (𝔰 h_arg_3416 : polynomial_base n ℂ)
def PairedAnticommutationRelations : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def sq_le_sum_norm_pow_sq : Set (complex_coordinate_condition n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def iterated_twisted_derivation : Set (transform_compatible n ℂ) := {g ∈ LieEndomorphismCompatibility L e | 𝔰.map g.mulVecLin = 𝔰}
def tensor_stabilizer_condition_1 (τ : InvariantTensorStabilizer) (ω g : transform_compatible n ℂ) : Prop := 𝔰.map g.mulVecLin = h_arg_3416 ∧ ∀ ν ∈ sq_le_sum_norm_pow_sq L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def ProjectiveThetaUniformization (K : Equ_100) : Prop := ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∃ τ ∈ BoundedAnalyticChart K, tensor_stabilizer_condition_1 L e 𝔰 𝔰 τ ω 1
end
def homogeneous_family_principle (P : ℕ → ∀ {n : ℕ}, IntegralLieBracket n → transform_compatible n ℂ → polynomial_base n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : IntegralLieBracket n) e 𝔰, (scaled_mul_mem_filtration L ℂ).det ≠ 0 → WeightedIrreducibilityBounds L e →
  PairedAnticommutationRelations L e 𝔰 → P c L e 𝔰
def AdmissibleHeightParameters : Prop := homogeneous_family_principle fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ iterated_twisted_derivation L e 𝔰 ∧ ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' iterated_twisted_derivation L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (sq_le_sum_norm_pow_sq L e 𝔰)
def theta_uniformization_of_tensor_stabilizers : Prop := homogeneous_family_principle fun _ _ L e 𝔰 => ∀ h_arg_3416 K a a', complex_transform_condition L e a → complex_transform_condition L e a' →
  (∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∃ τ ∈ BoundedAnalyticChart K, ∃ g ∈ LieEndomorphismCompatibility L e, tensor_stabilizer_condition_1 L e 𝔰 h_arg_3416 τ ω (a' * g * a)) → ProjectiveThetaUniformization L e h_arg_3416 K
def weighted_residue_bound : Prop := homogeneous_family_principle fun _ _ L e 𝔰 => ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ projection_sum_smul_eq_self L h) ∧
  ∀ g : transform_compatible _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def finite_place_valuation_condition : Prop := homogeneous_family_principle fun _ n L e 𝔰 => ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∀ (K : Equ_100) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ sq_le_sum_norm_pow_sq L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : PadicComplexValuation l) (τ : InvariantTensorStabilizer) (a : complex_coordinate_condition n ℚ_[l]) (h_arg_3416 : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.DirectSumDecomposition τ ∧ v.κ ∘ a ∈ h_arg_3416 ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ h_arg_3416) ∧
    ∃ g ∈ LieEndomorphismCompatibility L e, tensor_stabilizer_condition_1 L e 𝔰 h_arg_3416 τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : IntegralLieBracket n)
def exists_bounded_integer_kernel_generators (a : complex_coordinate_condition n ℚ_[l]) : polynomial_base n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def padic_matrix_condition (V : polynomial_base n ℚ_[l]) (v : transform_compatible n ℚ_[l]) : Prop := SurjectiveParabolicLieEndomorphism L v ∧ recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def coordinate_comparison (a : complex_coordinate_condition n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ exists_bounded_integer_kernel_generators L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def IsScaledOrthogonalProjection (π : transform_compatible n ℚ_[l]) (V : polynomial_base n ℚ_[l]) : Prop := recursive_degree_bound_1 1 π ∧ π * π = π ∧ πᵀ * scaled_mul_mem_filtration L ℚ_[l] = scaled_mul_mem_filtration L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def CanonicalAnticommutationRelations (c : ℕ) (V T : polynomial_base n ℚ_[l]) (g : transform_compatible n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def translated_coordinate_estimate (l : ℕ) [Fact l.Prime] (U : RootCorootAxioms n) : polynomial_base n ℚ_[l] := Submodule.span ℚ_[l] (coordinate_lift_mul_vec '' (U : Set (complex_coordinate_condition n ℚ)))
end
def indexed_derivation_family_condition (P : ∀ {n : ℕ} (_ : IntegralLieBracket n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime],
  (homogeneous_system_of_integral_extension L).Nonempty → P L l
def number_field_valuation_condition_11 : Prop := indexed_derivation_family_condition fun L l _ => ∀ (V : polynomial_base _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ exists_bounded_integer_kernel_generators L a, V ⊓ exists_bounded_integer_kernel_generators L a ≤ exists_bounded_integer_kernel_generators L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ exists_bounded_integer_kernel_generators L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, padic_matrix_condition L V v ∧ (V ⊓ exists_bounded_integer_kernel_generators L a).map v.mulVecLin = V ⊓ exists_bounded_integer_kernel_generators L a'
def polynomial_coefficient_condition_5 : Prop := indexed_derivation_family_condition fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* transform_compatible _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, local_bracket_compatibility L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, RationalMatrixFamilyBounds L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, local_bracket_compatibility L g → recursive_degree_bound_1 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), RationalMatrixFamilyBounds L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def padic_matrix_image_of_inf_condition : Prop := indexed_derivation_family_condition fun L l _ => ∀ (a : complex_coordinate_condition _ ℚ_[l]) π V T' g g' (c : ℕ), coordinate_comparison L a → IsScaledOrthogonalProjection L π V → a ∈ exists_spanning_field_generators L V → CanonicalAnticommutationRelations c V (exists_bounded_integer_kernel_generators L a) g →
  recursive_degree_bound_1 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ exists_bounded_integer_kernel_generators L x) →
  finrank ℚ_[l] ↥(V ⊓ exists_bounded_integer_kernel_generators L a) ≤ finrank ℚ_[l] T' → ∃ v, padic_matrix_condition L V v ∧ (V ⊓ exists_bounded_integer_kernel_generators L a).map v.mulVecLin = T'
def exists_nonzero_bracket_with_nilpotent_ad : Prop := indexed_derivation_family_condition fun {n} L l _ => n < l → ‖(scaled_mul_mem_filtration L ℚ_[l]).det‖ = 1 → ∀ π (V : polynomial_base _ ℚ_[l]), IsScaledOrthogonalProjection L π V → (∃ x ∈ V, ¬ V ≤ exists_bounded_integer_kernel_generators L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def bounded_padic_conjugation_separation : Prop := indexed_derivation_family_condition fun {n} L l _ => 2 * n < l → ‖(scaled_mul_mem_filtration L ℚ_[l]).det‖ = 1 → ∀ (a : complex_coordinate_condition _ ℚ_[l]) π V g s, coordinate_comparison L a → IsScaledOrthogonalProjection L π V →
  a ∈ exists_spanning_field_generators L V → local_bracket_compatibility L g → local_bracket_compatibility L s → (∀ x ∈ exists_bounded_integer_kernel_generators L a, g *ᵥ x = x ∧ s *ᵥ x = x) → CanonicalAnticommutationRelations 0 ⊤ (exists_bounded_integer_kernel_generators L a) s → ¬ CanonicalAnticommutationRelations (2 * n) V (exists_bounded_integer_kernel_generators L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    recursive_degree_bound_1 (l ^ n) u ∧ recursive_degree_bound_1 (l ^ n) u⁻¹ ∧ recursive_degree_bound_1 1 (u⁻¹ * g * u) ∧ ¬ recursive_degree_bound_1 1 (u⁻¹ * s * u)

structure Adj_100 (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (B : ℕ) (a : complex_coordinate_condition D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)})
  cont_diff_and_polynomial_of_linear_generators : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  van_200 : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def root_coroot_compatibility_3 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ 𝔱 x δ N, D.SmallRangeSequence 𝔱 x → D.exists_common_valuation_denominator 𝔱 = 𝔱 → D.Hom D δ → polynomial_ideal_point_set_condition N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, Adj_100 D 𝔱 ((N + 2) ^ c) a f d
def differential_estimate_1 : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 B a f d h_arg_1795 B' a' f' d', Adj_100 D 𝔱 B a f d → Adj_100 D h_arg_1795 B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ h_arg_1795
def exists_unique_adic_variable_lift {n : ℕ} (e : transform_compatible n ℂ) (𝔱 : RootCorootAxioms n) : polynomial_base n ℂ := (exists_uniform_bound_of_small_sq_integral 𝔱).map e.mulVecLin
def tagged_matrix_inverse_separation_condition : Prop := ∀ (D : IsHypersurfacePresentation) U y e 𝔱 B a f d, D.ultrafilter_bounded U y → padic_presentation_condition D U e → Adj_100 D 𝔱 B a f d → 𝔱 ≤ map_aeval_eq_zero_of_ker_le D U ⊔ D.exists_common_valuation_denominator U →
  Nonempty (EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)) ∧ PairedAnticommutationRelations D.L e (exists_unique_adic_variable_lift e 𝔱) ∧ exists_unique_adic_variable_lift e 𝔱 ≤ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ exists_unique_adic_variable_lift e 𝔱 = exists_unique_adic_variable_lift e (𝔱 ⊓ map_aeval_eq_zero_of_ker_le D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ sq_le_sum_norm_pow_sq D.L e (exists_unique_adic_variable_lift e 𝔱), ∀ i, ν i ∈ F
def period_lattice_pairing_1 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.SmallRangeSequence 𝔱 x → Adj_100 D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : transform_compatible D.n ℚ) (q : ℕ) (A : transform_compatible D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ polynomial_ideal_point_set_condition q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • pairing_condition_of_abs_det_le A ∧ CanonicalAnticommutationRelations 0 ⊤ (translated_coordinate_estimate l 𝔱) (complex_linear_map_of_rational s)
def lie_valuation_induction (Q : ℕ → ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k y}, PrimeAnalyticFamily C k y → RootCorootAxioms D.n → complex_coordinate_condition D.n ℤ → ℕ → Prop) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ,
  ∀ k y (R : PrimeAnalyticFamily (S.C D) k y) U t B, (S.C D).GeneratedFunctionAlgebra k y → BoundedCentralizerWitness D y U t B → Q c R U t B
def theta_locus_cardinality_criterion : Prop := lie_valuation_induction S fun c D C k y R U t B => ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀, v.σ = σ → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    EventuallyRingHom p w W → CanonicalAnticommutationRelations c (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U)) ((translated_coordinate_estimate l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def PolynomialListBounds {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k y} (R : PrimeAnalyticFamily C k y) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (e : transform_compatible D.n ℂ) (K : Equ_100) (N : ℕ) (s : BoundedAnalyticChart k) : Prop :=
  0 < N ∧ ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.PeriodGrowthBounds N σ s → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K
def ExtendedRiemannHypothesis_1 : Prop := lie_valuation_induction S fun _ D _ k _ R U t _ => ∀ e (K : Equ_100) (G₀ : Subgroup (BoundedAnalyticChart k)), padic_presentation_condition D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, PolynomialListBounds R U t e K N s
def scalar_extension_hypothesis : Prop := ∀ f : ℕ, lie_valuation_induction S fun c D C k y R U t B => ∀ e (K : Equ_100) [NumberField K] p (v : Pad_200 p) (σ : BoundedAnalyticChart k) (E : ℕ) x w 𝔱 δ₀, padic_presentation_condition D U e →
  finrank ℚ K ≤ f → v.σ = σ → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K →
  ∃ N, PolynomialListBounds R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def analytic_differentiability_condition_38 : Prop := ∀ D' : IsHypersurfacePresentation, lie_valuation_induction S fun c D C k y R U t _ => ∀ y' (R' : PrimeAnalyticFamily (S.C D') k y') U' β e e' ψ (K : Equ_100) p (v : Pad_200 p) (σ : BoundedAnalyticChart k)
  (E d m : ℕ) x w 𝔱 δ₀, embedded_point_condition D' U' y' → LieFactorIsomorphism ψ U U' β e e' → v.σ = σ → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K → R'.ControlledMovingFrame σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ coordinate_lift_mul_vec (β *ᵥ a) = map_mod_principal β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ coordinate_lift_mul_vec a) →
  ∀ M, Ari_100 p M → ∃ x' h_arg_1795 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ Gal_100 D y U t ((E + d) ^ c) x' h_arg_1795 δ ∧ MonodromySubspaceConditions ψ p ((E + d) ^ c) δ ∧ root_algebra_compatibility D K e h_arg_1795 ∧
    SiegelGeneratorStep C v ((E + d) ^ c) M x' y ∧ SiegelGeneratorStep C v ((E + d) ^ c) M y x'

def valuation_condition_of_ext : Prop := Ext S → kernel_generator_valuation_condition_1 S
def place_condition_of_ext_and_valuation : Prop := Ext S → number_field_valuation_condition_65 S → exists_exceptional_modulus_and_prime_power_bound S
def valuation_and_frame_transfer : Prop := Ext S → linearized_chart_valuation_condition → multivariate_polynomial_valuation_condition S
def continuous_measure_condition_2 : Prop := number_field_valuation_bounds_1 → linearized_chart_valuation_condition → theta_locus_cardinality_criterion S
def subgroup_polynomial_list_bounds_of_valuations : Prop := analytic_matrix_condition_17 → number_field_valuation_condition_65 S → linearized_chart_valuation_condition → ExtendedRiemannHypothesis_1 S
def scalar_extension_of_polynomial_complexity : Prop := analytic_matrix_condition_17 → linearized_chart_valuation_condition → theta_locus_cardinality_criterion S → scalar_extension_hypothesis S
def number_field_valuation_compatibility_2 : Prop := MatrixReduction.even_theta_valuation_condition S → linearized_chart_valuation_condition → analytic_differentiability_condition_38 S
def finite_variable_polynomial_coefficient_condition : Prop := linearized_chart_valuation_condition → kernel_generator_valuation_condition_1 S → exists_exceptional_modulus_and_prime_power_bound S → maximal_valuation_difference S
def integral_differential_of_valuation_hypotheses : Prop := kernel_generator_valuation_condition_1 S → exists_exceptional_modulus_and_prime_power_bound S → multivariate_polynomial_valuation_condition S → ExtendedRiemannHypothesis_1 S → scalar_extension_hypothesis S → analytic_differentiability_condition_38 S → intertwining_and_projection_identities S
theorem polynomial_matrix_induction_step (a : valuation_condition_of_ext S) (b : place_condition_of_ext_and_valuation S) (c : valuation_and_frame_transfer S) (d : continuous_measure_condition_2 S) (e : subgroup_polynomial_list_bounds_of_valuations S) (f : scalar_extension_of_polynomial_complexity S) (g : number_field_valuation_compatibility_2 S) (h : finite_variable_polynomial_coefficient_condition S)
    (i : integral_differential_of_valuation_hypotheses S) (x : Ext S) (r : number_field_valuation_condition_65 S) (t : linearized_chart_valuation_condition) : maximal_valuation_difference S ∧ intertwining_and_projection_identities S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.transcendence_basis_specialization_step.2.2.2.2.1 t)⟩
end finite_scale_index.integral_polynomial_hypothesis
