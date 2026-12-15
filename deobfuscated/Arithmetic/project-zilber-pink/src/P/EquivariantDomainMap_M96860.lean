import P.DefinableCoordinateBounds_M95363
import P.RationalBoxApproximation_M61568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv Ari_100 exists_monic_division_degree_bound)
open MatrixReduction (Num_100 WeightedIrreducibilityBounds)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)

variable (D : IsHypersurfacePresentation)
def FilteredValuationUnit (𝔱 : RootCorootAxioms D.n) (δ₀ : transform_compatible D.n ℚ) : Prop := root_datum_compatible D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def integer_polynomial_root_and_separation_bounds : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 x, root_coordinate_condition_2 D 𝔱 x → ∃ δ₀, FilteredValuationUnit D 𝔱 δ₀ ∧ (∀ δ, root_datum_compatible D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.complex_structure_intertwine x = aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀) P
def field_extension_polynomial_condition : Prop := ∀ (D : IsHypersurfacePresentation), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → exists_positive_trace_ratio δ *ᵥ x = x →
  D.OrderedFamilyIso D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ definable_coordinate_bounds δ, ‖b‖ = 1) ∧ ∀ P, rational_polynomial_condition (definable_coordinate_bounds δ) P → D.OrderedFamilyIso D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def complex_family_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y, C.GeneratedFunctionAlgebra k y → ∀ M, 0 < M → (∀ σ u u', C.GaloisLevelCompatibility σ y y u → C.GaloisLevelCompatibility σ y y u' →
  ConjugatePeriodLattice M (u M) (u' M)) ∧ ∃ E : BoundedLieFiltration, FiniteDimensional ℚ E ∧ ∀ σ u, bou_100 E σ → C.GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice M (u M) 1
def analytic_number_field_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), (∀ k y, C.GeneratedFunctionAlgebra k y → ∃ N, 0 < N ∧ ∀ p (v : Pad_200 p), ¬ p ∣ N → One v k → Num_100 C v y) ∧
  ∀ x, D.complex_matrix_function_condition x → ∃ k, C.GeneratedFunctionAlgebra k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.GaloisLevelCompatibility τ x x u → bou_100 k τ
def intermediate_field_polynomial_condition_40 : Prop := ∀ (n l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : transform_compatible n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → RankedValueSpace.RingBifiltration H μ c → RankedValueSpace.com_120 σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → RankedValueSpace.RingBifiltration H μ G
section
variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RankedValueSpace.RationalMatrixAlgebraConditions D C p)
def EquivariantDomainMap (x : complex_coordinate_condition D.n ℝ) (δ₀ : transform_compatible D.n ℚ) : Prop := integral_matrix_polynomial_bound.admissible_real_coordinates e.w C x ∧ (∃ d, d.Coprime p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d δ₀) ∧ integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ definable_coordinate_bounds δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ definable_coordinate_bounds δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def theta_ratio_frobenius_congruence (x : complex_coordinate_condition D.n ℝ) : Prop := ∀ x' u, C.GaloisLevelCompatibility e.v.σ x x' u → ∃ α, (∃ j, integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ j) α) ∧ integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (pairing_condition_of_abs_det_le (u M))) ∧ ∀ d β, Nat.Coprime d p → integral_matrix_polynomial_bound.WeightedPullbackData D D d β → integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β x' = x →
    ∀ (z : complex_coordinate_condition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (k : ℂ) • z → integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def factors_through_of_is_unit_jacobian : Prop := RankedValueSpace.uniform_matrix_algebra_condition fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def subfield_polynomial_condition : Prop := RankedValueSpace.uniform_matrix_algebra_condition fun e _ => ∀ x δ₀, EquivariantDomainMap e x δ₀ → theta_ratio_frobenius_congruence e x
def intermediate_field_polynomial_condition_18 : Prop := RankedValueSpace.prime_integrality_condition_1 → RankedValueSpace.automorphic_norm_condition_1 → factors_through_of_is_unit_jacobian
def intermediate_field_polynomial_bound_20 : Prop := F.CanonicalHeights_1 → F.card_common_zeros_le_of_not_dvd → fib_100.integer_exponent_data → field_extension_polynomial_condition → intermediate_field_polynomial_condition_40 → RankedValueSpace.prime_integrality_condition_1 → RankedValueSpace.automorphic_norm_condition_1 → RankedValueSpace.ranked_value_intermediate_field_condition → RankedValueSpace.padic_intertwiner_criterion → RankedValueSpace.ComplexMatrixHypotheses → RankedValueSpace.is_admissible_selector → factors_through_of_is_unit_jacobian → subfield_polynomial_condition
def even_theta_compatibility (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∃ k : BoundedLieFiltration, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, root_coordinate_condition_2 D 𝔱 x → FilteredValuationUnit D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : Pad_200 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) → (S.C D).GaloisLevelCompatibility w.σ x x u → ∃ ψ, root_datum_compatible D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (pairing_condition_of_abs_det_le (u M))) ∧ ∀ (z : complex_coordinate_condition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (k : ℂ) • z → integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def even_theta_condition_of_analytic_hypotheses : Prop := polynomial_family_property_1 → integer_polynomial_root_and_separation_bounds → field_extension_polynomial_condition → analytic_number_field_condition_1 → subfield_polynomial_condition → ∀ S, RankedValueSpace.theta_relation_condition S → even_theta_compatibility S
def even_theta_of_valuation_hypotheses : Prop := fib_100.integer_exponent_data → fib_100.multivariate_polynomial_condition_29 → polynomial_family_property_1 → integer_polynomial_root_and_separation_bounds → field_extension_polynomial_condition → complex_family_condition → analytic_number_field_condition_1 → integral_specialization_condition_2 → ∀ S, even_theta_compatibility S → RankedValueSpace.even_theta_relations_condition_1 S
def core_extension_condition_2 : Prop := fib_100.integer_exponent_data → fib_100.multivariate_polynomial_condition_29 → integer_polynomial_root_and_separation_bounds → field_extension_polynomial_condition → complex_family_condition → analytic_number_field_condition_1 → field_valuation_bound → height_bound_condition_3 → ∀ S, even_theta_compatibility S → RankedValueSpace.even_theta_relations_condition S
def polynomial_descent_condition_11 : Prop := field_extension_polynomial_condition → integral_polynomial_extension_condition → projector_of_arbitrarily_small_translates → RankedValueSpace.continuous_differential_condition

variable (C : D.LevelIndexedCoordinateFamily) (l : ℕ) [Fact l.Prime]
def PrimeAnalyticFamily (y : complex_coordinate_condition D.n ℝ) (σ : InvariantTensorStabilizer) (a : transform_compatible D.n ℤ_[l]) : Prop := ∃ u, C.GaloisLevelCompatibility σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def padic_matrix_polynomial_condition {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : transform_compatible n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def even_theta_power_transfer (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : BoundedLieFiltration) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : Pad_200 p) a, ¬ p ∣ r → One v E → PrimeAnalyticFamily (S.C D) l y v.σ a → padic_matrix_polynomial_condition Q a) →
    ∀ σ a, bou_100 k σ → PrimeAnalyticFamily (S.C D) l y σ a → padic_matrix_polynomial_condition Q (a ^ c)
def intermediate_field_polynomial_compatibility : Prop := fib_100.integer_exponent_data → fib_100.multivariate_polynomial_condition_29 → integral_polynomial_condition_9 → field_extension_polynomial_condition → complex_family_condition → analytic_number_field_condition_1 → integral_polynomial_condition_40 → continuous_field_condition → ∀ S, IntegralValuations_3.theta_presentation_condition S → even_theta_power_transfer S

end finite_scale_index.has_prescribed_valuation_exponents
