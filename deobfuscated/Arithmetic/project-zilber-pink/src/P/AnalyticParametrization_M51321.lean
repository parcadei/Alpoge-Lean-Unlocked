import P.RationalBoxApproximation_M61568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
def AnalyticParametrization (P : WittCoordinateLift e) (b : transform_compatible e.s.N e.K) (γ : transform_compatible D.n (EventuallyRingHom p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, IsUnit h ∧ RingBifiltration e.H e.μ h ∧ CompatibleLevelCorrespondences P h b) ∧ b.map e.σ = b ∧ γ ∈ exists_subgroup_matrix_decomposition D p 3 ∧
    RationalAndLocalMatrixData e.v.σ P (P.exists_congruent_factor γ) ∧ ∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ
def rel_101 {n : ℕ} {F : Type} [Field F] (g : transform_compatible n F) : Prop := (minpoly F g).Separable
def subset_polynomial (P : WittCoordinateLift e) (γ η : transform_compatible D.n (EventuallyRingHom p)) (j : transform_compatible e.s.N e.K) : Prop := RationalBoxApproximation P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def isa_101 {n : ℕ} (p : ℕ) (a : complex_coordinate_condition n ℚ) : complex_coordinate_condition n (EventuallyRingHom p) := fun i _ => (a i : ℚ_[_])
def auxiliary_prime_matrix_condition (D : IsHypersurfacePresentation) (q : {q : Nat.Primes // q.1 ≠ p}) (η : transform_compatible D.n (EventuallyRingHom p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def local_matrix_level_condition {n : ℕ} (N : ℕ) (η : transform_compatible n (EventuallyRingHom p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, matrix_congruent_at_level 1 ((d : EventuallyRingHom p) • ((N : EventuallyRingHom p) • η) ^ k) 0
def absolute_value_hypothesis : Prop := uniform_matrix_algebra_condition fun {_ C _ _} e _ => ∀ y u, MatrixReduction.Num_100 C e.v y → C.GaloisLevelCompatibility e.v.σ y y u →
  ∃ E b γ, TwoPointTestFunction u γ ∧ AnalyticParametrization (⟨y, 1, E⟩ : WittCoordinateLift e) b γ
def theta_valuation_condition : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e c => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → complex_line_coefficient P γ ∧
  (∀ η j, RationalBoxApproximation P η j → (∀ η' j', RationalBoxApproximation P η' j' → RationalBoxApproximation P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ subset_polynomial P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) → ∃ j, RationalBoxApproximation P η j
def relation_locus_of_analytic_parametrization : Prop := uniform_matrix_algebra_condition fun e _ => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → ∀ q, rel_101 (γ.map (· q))
def intermediate_extension_bound_1 : Prop := uniform_matrix_algebra_condition fun e _ => ∀ (P : WittCoordinateLift e) b γ, AnalyticParametrization P b γ → rel_101 b ∧ ∀ η j, subset_polynomial P γ η j → rel_101 j
def EvenAutomorphicFunctionConditions (D : IsHypersurfacePresentation) (t : complex_coordinate_condition D.n ℤ) (θ : transform_compatible D.n ℚ) (N : ℕ) : Prop := integral_matrix_polynomial_bound.WeightedPullbackData D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0
def bounded_witness_of_ad_mul_vec_eq_zero : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : complex_coordinate_condition D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, EvenAutomorphicFunctionConditions D t θ N
def matrix_index_list_1 : Prop := uniform_matrix_algebra_condition fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : WittCoordinateLift e) b γ u, 2 < q.1.1 → AnalyticParametrization P b γ →
  C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → MatrixReduction.WeightedIrreducibilityBounds D q.1.1 P.y → ConjugatePeriodLattice q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ auxiliary_prime_matrix_condition D q η) ∧ ∀ t θ N, Nat.Coprime N p → EvenAutomorphicFunctionConditions D t θ N →
    ad D.L ℝ P.y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 → MatrixReduction.EquivariantDomainMap q.1.1 u t → ∃ η ∈ e.eventual_transform_set, CompatibleValuationFamily P (P.exists_congruent_factor η) ∧ η * γ = γ * η ∧ auxiliary_prime_matrix_condition D q η ∧
      η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∧ local_matrix_level_condition ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, matrix_level_condition ((q.1.1 * N) ^ j) η
def rational_box_arithmetic_condition : Prop := embedding_family_condition fun e _ => ∀ (b : transform_compatible e.s.N e.K) (s : Finset (transform_compatible e.s.N e.K)), b ∈ growth_subalgebra.G e.H ⊤ ⊤ → rel_101 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring ∧ rel_101 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.Gal_100 ⊤ ϱ ∧ e.root_datum_compatible ϱ b ∧ ∀ j ∈ s, e.root_datum_compatible ϱ j
structure PermutedRelationCompatibility (Y : ℕ → WittCoordinateLift e → transform_compatible e.s.N e.K → WittCoordinateLift e → Prop) (c : ℕ) (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (P : WittCoordinateLift e) (b : transform_compatible e.s.N e.K)
    (γ : transform_compatible D.n (EventuallyRingHom p)) (ϱ : transform_compatible e.s.N ℂ) (N f : ℕ) (h₁ : transform_compatible e.s.N e.K) (Q Z : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.SiegelGeometryCoreHypotheses Λ e.μ b h₁
  on : Z.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ ev g, Δ.power_series_evaluation_condition (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, EtaleSolution Z c x h ∧ Lie.ProductFieldAutomorphism e.H.L h
  fix : ∀ η j, subset_polynomial P γ η j → e.root_datum_compatible ϱ j → Eq (Z.exists_congruent_factor η) (Z.exists_fraction_of_adjoin_eq j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ multivariate_polynomial_analytic_hypothesis.exists_monic_division_degree_bound c p ∧ ∀ i, ∃ u u', C.GaloisLevelCompatibility (e.v.σ ^ (f * i)) Z.y Z.y u ∧ TwoPointTestFunction u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def projective_image_with_scalar_integrality : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e c => ∀ c₀ Y, LevelCorrespondenceLifting e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), AnalyticParametrization P b γ → e.SiegelGeometryCoreHypotheses Λ e.μ b 1 → e.Gal_100 Λ ϱ →
  e.root_datum_compatible ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, PermutedRelationCompatibility Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def valuative_field_condition_2 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ (Z : WittCoordinateLift e) c x h η j q, EtaleSolution Z c x h → Lie.ProductFieldAutomorphism e.H.L h → η ∈ e.eventual_transform_set →
  j ∈ growth_subalgebra.G e.H ⊤ ⊤ → Eq (Z.exists_congruent_factor η) (Z.exists_fraction_of_adjoin_eq j) →
  auxiliary_prime_matrix_condition D q η → ∃ 𝔱 δ d, root_coordinate_condition_2 D 𝔱 Z.y ∧ root_datum_compatible D 𝔱 δ ∧ Nat.Coprime d p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d δ ∧ skew_adjoint_of_hermitian_contraction p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.eventual_transform_set, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ isa_101 p a = isa_101 p a) ∧
    ∀ ϱ, e.Gal_100 ⊤ ϱ → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ growth_subalgebra.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.root_datum_compatible ϱ j'

def invariant_eq_prod_one_sub_sq (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Set (complex_coordinate_condition D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set U : Set (complex_coordinate_condition D.n ℝ)))}
def witt_lift_compatible (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (P : WittCoordinateLift e) : Prop :=
  P.E.mulVec '' invariant_eq_prod_one_sub_sq D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def GeneralPosition_1 (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop := D.SmallRangeSequence U y ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def even_theta_number_field_witnesses (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → ∀ (g : LocalSubgroupData D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y →
  (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D (S.C D) p), e.toLocalSubgroupData = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → MatrixReduction.Num_100 (S.C D) e.v y ∧ ∀ (P : WittCoordinateLift e) b γ, P.y = y → AnalyticParametrization P b γ →
        ∃ E b' Λ, AnalyticParametrization (⟨y, 1, E⟩ : WittCoordinateLift e) b' γ ∧ witt_lift_compatible U t Λ (⟨y, 1, E⟩ : WittCoordinateLift e)
def compatible_galois_orbit_of_witt_lift : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ U t Λ (P : WittCoordinateLift e) b γ η j ϱ, GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P → AnalyticParametrization P b γ → subset_polynomial P γ η j →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → (∀ a ∈ U, η *ᵥ isa_101 p a ∈ Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))) →
  e.Gal_100 ⊤ ϱ → e.root_datum_compatible ϱ b → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) ∧ ∃ h_loc_11591, e.Gal_100 Λ h_loc_11591 ∧ ∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g
def finite_feature_condition (C : D.LevelIndexedCoordinateFamily) (v : Pad_200 p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) ∧ ∀ α, integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq C v (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) * (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) y') ^ k * multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq C v y') ≤
    p ^ a * (multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq C v (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y') * (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) y) ^ k * multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq C v y))
def height_lower_bound_under_transport : Prop := uniform_matrix_algebra_condition fun {_ C _ _} e _ => ∀ j, ∃ a, finite_feature_condition C e.v j a
def has_bounded_valuation_representation (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → Lie.Isn_100 D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : Pad_200 p) j, c < p →
  finite_feature_condition (S.C D) v j ((j * p + 2) ^ c)
def even_theta_compatibility : Prop := uniform_matrix_algebra_condition fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → LevelCorrespondenceLifting e c₀ Y →
  GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P →
  AnalyticParametrization P b γ → (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) → PermutedRelationCompatibility Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → finite_feature_condition C e.v (2 * N) a →
  ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U P.y, ∃ (w : ℕ → matrix_transformation_group D.n) (w' : transform_compatible D.n (EventuallyRingHom p)) (E : OrthogonalTripotentDecomposition e), w' ∈ exists_subgroup_matrix_decomposition D p 3 ∧ TwoPointTestFunction (fun M => (w M).1) w' ∧
    orbit_approximation (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, Ari_100 p M → (w M ∈ D.norm_kronecker_eq_mul 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C e.v E' M P.y (arithmeticAction_1 (w M) x) ∧ multivariate_polynomial_analytic_hypothesis.SiegelGeneratorStep C e.v E' M (arithmeticAction_1 (w M) x) P.y

end finite_scale_index.RankedValueSpace
