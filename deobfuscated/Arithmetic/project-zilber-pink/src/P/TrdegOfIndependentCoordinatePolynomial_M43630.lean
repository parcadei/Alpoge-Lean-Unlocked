import P.PadicComplexValuation_M55511
import P.ExistsLocalAnalyticTest_M73067

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix NumberField
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open E (Equ_100 embedded_point_condition)
open indexed_polynomial_row (satisfies_polynomial_system_1 BoundedCentralizerWitness padic_presentation_condition Gal_100 LieFactorIsomorphism MonodromySubspaceConditions map_aeval_eq_zero_of_ker_le scaled_matrix_product_expansion chart_valuation_level_condition root_algebra_compatibility SubmoduleLimitModel admissible_matrix_sequence Sig_100 coordinate_set_bound exists_large_orbit_image_subset matrix_transform_compatible valuation_size_condition ThetaOrbitSeparation)
open polynomial_differentiation_condition_1 (com_124 quadratic_forms_eq_sum_embeddings has_valuation_pullback_bounds)
open W (valuative_differential_condition bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation bifiltration_and_deriv_compatibility_of_over)

abbrev IntegralFieldRealization := Nat.Primes
abbrev growth_subalgebra (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def admissible_polynomial_family_estimate (l : ℕ) [Fact l.Prime] : growth_subalgebra n →* rational_transform_condition_1 n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def exists_factorial_unit_threshold_of_std : matrix_transformation_group n →* growth_subalgebra n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def bounded_analytic_chart_of_prime {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) : rational_transform_condition_1 n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def finite_type_countable_fibre_relations {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def WeightedAutomorphyFactor (L : IntegralLieBracket n) (a : complex_coordinate_condition n ℂ) (u : ℂ) (g : transform_compatible n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : IsHypersurfacePresentation) : Subgroup (growth_subalgebra D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def integral_field_condition : Prop := ∀ D : IsHypersurfacePresentation, (∀ g ∈ G D.L ℚ, (∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.OrderedFamilyIso D g.1) ∧
    ((∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : IntegralFieldRealization, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖⁻¹ (admissible_polynomial_family_estimate l g)) ↔ polynomial_ideal_point_set_condition M g.1) ∧ (3 ∣ M →
    (g ∈ (D.norm_kronecker_eq_mul M).map exists_factorial_unit_threshold_of_std ↔ g ∈ Q D ∧ ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l g ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → multivariate_polynomial_analytic_hypothesis.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def polynomial_coefficient_condition_5 : Prop := ∀ D, valuative_differential_condition D → ∀ (T : Finset IntegralFieldRealization) (g : ∀ l : IntegralFieldRealization, rational_transform_condition_1 D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ arithmetic_matrix_subgroup D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : IntegralFieldRealization, (g l)⁻¹ * admissible_polynomial_family_estimate l q ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) ‖(M : ℚ_[l])‖

structure LocalSubgroupData (D : IsHypersurfacePresentation) (M : ℕ) (δ w : growth_subalgebra D.n) where
  (K' P : ∀ l : IntegralFieldRealization, Subgroup (rational_transform_condition_1 D.n l))
  t : ∀ l : IntegralFieldRealization, rational_transform_condition_1 D.n l
  e : ∀ l : IntegralFieldRealization, transform_compatible D.n ℚ_[l]
  (I J : IntegralFieldRealization → ℕ)
  T : Finset IntegralFieldRealization
  pos : valuative_differential_condition D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, Moc_103 D.L (K' l) (P l) (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * admissible_polynomial_family_estimate l q ∈ K' l
section
variable {D : IsHypersurfacePresentation} {M : ℕ} {δ w : growth_subalgebra D.n} (g : LocalSubgroupData D M δ w)
def LocalSubgroupData.Γ : Subgroup (matrix_transformation_group D.n) := D.norm_kronecker_eq_mul 3 ⊓ ⨅ l, (g.K' l).comap ((admissible_polynomial_family_estimate l).comp exists_factorial_unit_threshold_of_std)
def LocalSubgroupData.Adj_101 : Set (growth_subalgebra D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * admissible_polynomial_family_estimate l q ∈ g.K' l}
def LocalSubgroupData.FilteredValuationUnit (R : Finset (growth_subalgebra D.n)) : Prop := ↑R ⊆ g.Adj_101 ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (admissible_polynomial_family_estimate l q')⁻¹ * d * admissible_polynomial_family_estimate l q ∈ prime_level_subgroup_1 D.L l) → q = q'
end
def scale_step_realization : Prop := ∀ (D : IsHypersurfacePresentation) M δ w (g : LocalSubgroupData D M δ w), Sig_100 D g.Γ M ∧ (∀ q ∈ g.Adj_101, polynomial_ideal_point_set_condition M q.1) ∧ ∃ R R' : Finset (growth_subalgebra D.n),
  R' ⊆ R ∧ ↑R ⊆ g.Adj_101 ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.Adj_101, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map exists_factorial_unit_threshold_of_std) ∧ g.FilteredValuationUnit R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def polynomial_field_descent_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : growth_subalgebra D.n × growth_subalgebra D.n → Set (growth_subalgebra D.n)), D.n ≤ n →
  TaggedMatrixPreservation D 3 k z Δ → Sig_100 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ polynomial_ideal_point_set_condition N a.1) ∧
          ∀ γ ∈ (D.norm_kronecker_eq_mul 3).map exists_factorial_unit_threshold_of_std, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (growth_subalgebra D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map exists_factorial_unit_threshold_of_std) →
  coordinate_set_bound D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation δ.1.1 x = x ∧ aeval_eq_zero_iff_of_prime_relation δ.2.1 x = x ∧ y = aeval_eq_zero_iff_of_prime_relation g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def scalar_field_extension_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : LocalSubgroupData D M δ w), D.n ≤ n → TaggedMatrixPreservation D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ polynomial_ideal_point_set_condition N a.1 ∧ aeval_eq_zero_iff_of_prime_relation a.1 x = x) →
  coordinate_set_bound D g.Γ {y | ∃ q ∈ g.Adj_101, y = aeval_eq_zero_iff_of_prime_relation q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure Int_101 (D D₁ : IsHypersurfacePresentation) (F : Equ_100) (ε : transform_compatible D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → transform_compatible D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  eval_eq_zero_of_aeval_eq_zero_of_indep : valuative_differential_condition D₁ ∧ 0 < q ∧ bounded_presentation_embedding D D₁ (finite_type_countable_fibre_relations ℚ ι) 1 q ∧ (scaled_mul_mem_filtration D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.matrix_sequence_congruence D, ∃ ω' ∈ W.matrix_sequence_congruence D₁, finite_type_countable_fibre_relations ℚ ι * ω = ω' * finite_type_countable_fibre_relations ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.matrix_sequence_congruence D₁ ⊤ (O i)
  sec_103 : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * finite_type_countable_fibre_relations ℂ ι = J ∧ J * J' ∈ exists_common_valuation_denominator D₁.L ℂ ∧ (∀ ω ∈ exists_common_valuation_denominator D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : matrix_defined_over_coordinates F J ∧ matrix_defined_over_coordinates F J' ∧ inv_smul_labelled_row_array q J ∧ inv_smul_labelled_row_array q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ characters_agree_on_domain F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ characters_agree_on_domain F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def PeriodUniformization (F : Equ_100) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def scaled_presentation_condition : Prop := ∀ D, valuative_differential_condition D → ∀ f, ∃ c : ℕ, ∀ (F : Equ_100) [NumberField F] (ε : transform_compatible D.n ℂ), PeriodUniformization F → Module.finrank ℚ F ≤ f → matrix_defined_over_coordinates F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ exists_common_valuation_denominator D.L ℂ → (∀ ω ∈ exists_common_valuation_denominator D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : IsHypersurfacePresentation) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (Int_101 D D₁ F ε q)
section
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)
def Int_101.ext (R : Type) [CommRing R] (k : transform_compatible D.n R) : transform_compatible D₁.n R := ∑ i, finite_type_countable_fibre_relations R (b.O i * b.ι) * k * finite_type_countable_fibre_relations R (b.X i)
def Int_101.bounded_lattice_pairs_of_mem (A : growth_subalgebra D₁.n) (A₀ : transform_compatible D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * com_124 A.1 = A₀ * b.J'
def Int_101.trdeg_of_independent_coordinate_polynomials (R : Finset (growth_subalgebra D₁.n)) : Finset (ThetaOrbitSeparation D D₁) := R.image fun a => a⁻¹.1 * finite_type_countable_fibre_relations ℚ b.ι
structure Int_101.ProjectiveBoxChart {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) (L : Equ_100) (e₀ : transform_compatible D.n ℂ) (h₀ x₀ : complex_coordinate_condition D.n ℂ) (e₁ e : transform_compatible D₁.n ℚ_[l])
    (h h' x : complex_coordinate_condition D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (characters_agree_on_domain L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def derivation_tower_condition (P : ∀ {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ}, Int_101 D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : Int_101 D D₁ F ε q), ε ∈ exists_common_valuation_denominator D.L ℂ → P b
def intermediate_field_matrix_condition_4 : Prop := derivation_tower_condition fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * finite_type_countable_fibre_relations K b.ι = finite_type_countable_fibre_relations K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, matrix_defined_over_coordinates F A₀.1 → ∃ A, b.bounded_lattice_pairs_of_mem A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure GeneratedFunctionAlgebra (D D' : IsHypersurfacePresentation) where
  (y x x' : complex_coordinate_condition D.n ℝ)
  (U 𝔱 h_arg_1795 : RootCorootAxioms D.n)
  t : complex_coordinate_condition D.n ℤ
  U' : RootCorootAxioms D'.n
  β : ThetaOrbitSeparation D D'
  e : transform_compatible D.n ℂ
  e' : transform_compatible D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : Equ_100
structure AbelianUniformizationData_1 {D D' : IsHypersurfacePresentation} (i : GeneratedFunctionAlgebra D D') (c q : ℕ) where
  (δ δ' : transform_compatible D.n ℚ)
  R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral i.𝔱)
  R' : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral i.h_arg_1795)
  (L L' : Equ_100)
  ε : transform_compatible D.n ℂ
  μ : complex_coordinate_condition D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : valuative_differential_condition D ∧ D.ultrafilter_bounded i.U i.y ∧ LieFactorIsomorphism i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ root_algebra_compatibility D i.F i.e i.h_arg_1795 ∧ IsLeast {N | chart_valuation_level_condition i.ψ (i.p * i.p') N} i.N
  definable_coordinate_bounds : ArithmeticProjectorData i.x δ R L q ∧ ArithmeticProjectorData i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  mul_ad_eq_zero_of_weights : PrimitiveIdempotentData D i.U i.𝔱 i.t i.e ε μ w q ∧ scaled_matrix_product_expansion D i.U i.t ≤ i.h_arg_1795 ∧ ZeroFreePolydisc D.L D'.L i.e i.e' i.ψ ∧ R.EvenHeightInequalities i.e ∧ R'.EvenHeightInequalities i.e ∧ inv_smul_labelled_row_array q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → BoundedMatrixComparison D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : PeriodUniformization i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ matrix_defined_over_coordinates (L ⊓ i.F) i.e ∧ matrix_defined_over_coordinates (L ⊓ i.F) ε ∧ matrix_defined_over_coordinates (L ⊓ i.F) i.ψ ∧
    (∀ (l : IntegralFieldRealization) (v : PadicComplexValuation l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.DirectSumDecomposition σ → ∃ τ ∈ s, characters_agree_on_domain i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def hypersurface_size_condition_2 : Prop := ∀ D D' : IsHypersurfacePresentation, valuative_differential_condition D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : Equ_100) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → Gal_100 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' h_arg_1795 δ' N, BoundedCentralizerWitness D y U t B → embedded_point_condition D' U' y' →
      (∃ N ≤ B, D'.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D' U') N) → LieFactorIsomorphism ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → MonodromySubspaceConditions ψ p E δ →
      Gal_100 D y U t E x' h_arg_1795 δ' → MonodromySubspaceConditions ψ p' E δ' → root_algebra_compatibility D K e h_arg_1795 → IsLeast {N | chart_valuation_level_condition ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (AbelianUniformizationData_1 ⟨y, x, x', U, 𝔱, h_arg_1795, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ}
structure LocalModelCompatibility (s : AbelianUniformizationData_1 i c q) where
  (h x E F hw : complex_coordinate_condition D.n ℂ)
  B : Prop
  𝓛 : Finset IntegralFieldRealization
  a : IntegralFieldRealization → ℕ
  v : ∀ l : IntegralFieldRealization, PadicComplexValuation l
  r : IntegralFieldRealization → ℝ
  sum_vanishes_iff_on_uniqueness_sets : LocalConjugateCompatibility s.R (exists_uniform_bound_of_small_sq_integral i.h_arg_1795) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ EtaleSolution D.L (v l).toVal (exists_uniform_bound_of_small_sq_integral i.𝔱) c i.e i.ψ h hw (r l)
def LocalModelCompatibility.N {s : AbelianUniformizationData_1 i c q} (τ : LocalModelCompatibility s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure IntegralHypersurfaceExtension {s : AbelianUniformizationData_1 i c q} (τ : LocalModelCompatibility s) (c₁ C C' q₁ : ℕ) where
  D₁ : IsHypersurfacePresentation
  b : Int_101 D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : growth_subalgebra D₁.n)
  g : LocalSubgroupData D₁ M δ w
  d : ∀ l ∈ τ.𝓛, LocalMatrixAlgebraData D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  iterated_directional_deriv : δ ≠ 1 ∧ b.bounded_lattice_pairs_of_mem w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ polynomial_ideal_point_set_condition q₁ a.1 ∧ aeval_eq_zero_iff_of_prime_relation a.1 (aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) i.x) = aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.ProjectiveBoxChart (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = prime_level_subgroup_1 D₁.L l ∧ g.P l = bounded_linear_family D₁.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def universal_height_condition (P : ℕ → ∀ {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ}, AbelianUniformizationData_1 i c q → Prop) : Prop := ∀ D D' : IsHypersurfacePresentation, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : GeneratedFunctionAlgebra D D') q (s : AbelianUniformizationData_1 i c q), P C s
def sized_field_extension_condition : Prop := universal_height_condition fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : LocalModelCompatibility s, i.N ≤ (q * τ.N) ^ C
def polynomial_method_condition_1 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : IsHypersurfacePresentation) (i : GeneratedFunctionAlgebra D D') c q q₁ (s : AbelianUniformizationData_1 i c q) (τ : LocalModelCompatibility s) (b : Int_101 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (scaled_mul_mem_filtration D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.bounded_lattice_pairs_of_mem w s.w.1 → b.bounded_lattice_pairs_of_mem δ δ₀ → WeightedAutomorphyFactor D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).DirectSumDecomposition ρ → characters_agree_on_domain i.F ρ (.refl ℂ) → characters_agree_on_domain s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : LocalMatrixAlgebraData D₁.L l c₁ (τ.a l) β τ.B (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) t₀), d.t₀ = t₀ ∧ b.ProjectiveBoxChart (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def period_lattice_pairing_1 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : IsHypersurfacePresentation) (i : GeneratedFunctionAlgebra D D') c q q₁ (s : AbelianUniformizationData_1 i c q) (τ : LocalModelCompatibility s) (b : Int_101 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).DirectSumDecomposition ρ → characters_agree_on_domain i.F ρ (.refl ℂ) → characters_agree_on_domain s.L ρ (.refl ℂ)) →
  ∃ (δ w t : growth_subalgebra D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.bounded_lattice_pairs_of_mem w s.w.1 ∧ b.bounded_lattice_pairs_of_mem δ δ₀ ∧ WeightedAutomorphyFactor D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ polynomial_ideal_point_set_condition (q₁ ^ C) a.1 ∧ aeval_eq_zero_iff_of_prime_relation a.1 (aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) i.x) = aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} ∧
    ∀ l : IntegralFieldRealization, (l.1 ∣ i.p * i.p' → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) 1 (admissible_polynomial_family_estimate l t)) ∧ (l ∉ τ.𝓛 → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (admissible_polynomial_family_estimate l t)) ∧ (l ∈ τ.𝓛 →
      has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (admissible_polynomial_family_estimate l t) ∧ ∀ β t₀ (d : LocalMatrixAlgebraData D₁.L l c₁ (τ.a l) β τ.B (admissible_polynomial_family_estimate l δ) (admissible_polynomial_family_estimate l w) t₀),
        b.ProjectiveBoxChart (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * admissible_polynomial_family_estimate l t))
def sized_field_height_bound : Prop := ∀ D D' : IsHypersurfacePresentation, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : GeneratedFunctionAlgebra D D') q (s : AbelianUniformizationData_1 i c q) (τ : LocalModelCompatibility s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : LocalModelCompatibility s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (IntegralHypersurfaceExtension τ' c₁ C C' q₁)
def local_section_map_property (P : ℕ → ∀ {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} {c₁ C C' q₁ : ℕ}, IntegralHypersurfaceExtension τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : IsHypersurfacePresentation) (i : GeneratedFunctionAlgebra D D') q (s : AbelianUniformizationData_1 i c q) (τ : LocalModelCompatibility s) q₁ (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁), P k κ
end finite_scale_index.finitary_prime_condition
