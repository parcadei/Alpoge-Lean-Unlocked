import P.MapAevalEqZeroOfKerLe_M21020
import P.GradedFractionGenerators_M76023

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Complex MvPolynomial
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition TaggedMatrixPreservation BoundedAlgebraicInteger bounded_complex_family)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds com_124)
open E (Equ_100 conjugate_orbit_condition ComplexVectorPairData measure_continuity_condition_5)
open fib_100 (finite_index_span_condition)
variable (S : DerivationEmbeddingInvariance)
def exists_local_analytic_test (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) : Set (complex_coordinate_condition D.n ℝ → ℂ) := {f | is_weight_form D Γ k f}
def BoundedTranscendenceData (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (U : RootCorootAxioms D.n) (x : complex_coordinate_condition D.n ℝ) (d : ℕ) : Prop := ideal_tuple_condition (exists_local_analytic_test D Γ) (D.analytic_sequence_of_auxiliary_hypotheses U x) (D.dyadic_quadratic_valuation_bound U x) d
def fixes_complex_span {n : ℕ} {ι : Type} (δ : ι → transform_compatible n ℚ) : RootCorootAxioms n := ⨅ j, LinearMap.ker (δ j - 1).mulVecLin

def differential_polynomial_condition_5 : Prop := ∀ D : IsHypersurfacePresentation, (∀ Γ, GradedFractionGenerators (exists_local_analytic_test D Γ)) ∧ (∀ M (κ : Type) [Fintype κ] θ 𝒯, D.Base M (κ := κ) θ 𝒯 →
    ∃ k₀, ProjectiveGradedGenerators D.X θ 𝒯 (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) k₀) ∧ ∀ α Γ Γ' k f, D.OrderedFamilyIso D α → Γ ≤ D.norm_kronecker_eq_mul 1 → Γ' ≤ D.norm_kronecker_eq_mul 1 →
    (∀ γ ∈ Γ', ∃ γ' ∈ Γ, pairing_condition_of_abs_det_le γ'.1 * α = α * pairing_condition_of_abs_det_le γ.1) → f ∈ exists_local_analytic_test D Γ k → (fun x => f (aeval_eq_zero_iff_of_prime_relation α x) / D.automorphy_factor_pow_ne_zero_and_continuous (com_124 α) x ^ k) ∈ exists_local_analytic_test D Γ' k
def graded_vanishing_filtration_bound_2 : Prop := ∀ (D : IsHypersurfacePresentation) Γ Γ' M B Z y₀ (s : Finset (matrix_transformation_group D.n)), Sig_100 D Γ M → Sig_100 D Γ' M → Γ ≤ Γ' → B ⊆ D.X → function_family_on_set (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) B →
  y₀ ∈ B → fib_100.SubspaceDivisorData D M Z → mem_of_iterate_smul_relation Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction_1 a y₀ ∉ Z) → y₀ ∉ Z →
  (∀ γ ∈ Γ', arithmeticAction_1 γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, log_height_le_finrank_mul (exists_local_analytic_test D Γ' (k + C)) B m → log_height_le_finrank_mul (exists_local_analytic_test D Γ k) B (s.card * m)
def analytic_differentiability_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z : _ → Fin r → ℂ) Δ U x, TaggedMatrixPreservation D M w z Δ → D.lie_subspace_compatible U x →
  ∃ I : Fin (D.dyadic_quadratic_valuation_bound U x + 1) → Fin r, complex_coordinate_family_condition_on (D.analytic_sequence_of_auxiliary_hypotheses U x) fun y => z y ∘ I
def polynomial_differentiation_condition : Prop := ∀ (D : IsHypersurfacePresentation) w r (z : _ → Fin r → ℂ) Δ Γ M U x d (s : Finset (matrix_transformation_group D.n)), TaggedMatrixPreservation D 3 w z Δ → Sig_100 D Γ M → D.lie_subspace_compatible U x →
  BoundedTranscendenceData D (D.norm_kronecker_eq_mul 3) U x d → (∀ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U x = D.analytic_sequence_of_auxiliary_hypotheses U x → ∃ a ∈ s, γ * a⁻¹ ∈ Γ) →
  BoundedTranscendenceData D Γ U x ((Δ + D.n) ^ (2 * D.n) * s.card * d)
def scaling_hypothesis : Prop := ∀ n s, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → transform_compatible D.n ℚ),
  D.n ≤ n → TaggedMatrixPreservation D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ polynomial_ideal_point_set_condition N (δ i j) ∧ aeval_eq_zero_iff_of_prime_relation (δ i j) (x i) = x i) →
  (Function.Injective fun i => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.SmallRangeSequence (fixes_complex_span (δ i)) (x i) ∧ BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) (fixes_complex_span (δ i)) (x i) (d i)
def hypersurface_action_compatibility : Prop := ∀ (D : IsHypersurfacePresentation) w r (z : _ → Fin r → ℂ) Δ M V y y₁ d, TaggedMatrixPreservation D 3 w z Δ → 0 < M → 3 ∣ M → D.lie_subspace_compatible V y →
  y₁ ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator V) y → BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) V y₁ d → BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) V y ((Δ + D.n) ^ (4 * D.n) * d)
def differential_polynomial_condition_2 : Prop := ∀ n, ∃ c : ℕ, ∀ (f : Polynomial ℤ) (B : ℕ), f.Monic → f.natDegree ≤ n → (∀ a ∈ f.rootSet ℂ, ‖a‖ ≤ B) →
  ∃ (P : MvPolynomial (Fin 2) ℤ) (q : Polynomial ℤ) (m z₀ : ℕ), P.totalDegree ≤ c ∧ q.natDegree ≤ c ∧
    (∀ μ, |P.coeff μ| ≤ (B + 2) ^ c) ∧ (∀ i, |q.coeff i| ≤ (B + 2) ^ c) ∧ 0 < m ∧ m + z₀ ≤ (B + 2) ^ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0 ∧
    Set.InjOn (fun a => aeval ![(z₀ : ℂ), a] P) (f.rootSet ℂ) ∧ ∀ a ∈ f.rootSet ℂ,
      HasDerivAt (fun z : ℂ => aeval ![z, a] P / Polynomial.aeval z q) (m * a) 0 ∧ ∀ z : ℂ,
        (a = 0 ∨ z = 0 → aeval ![z, a] P = Polynomial.aeval z q) ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
          aeval ![z, a + b] P * Polynomial.aeval z q = aeval ![z, a] P * aeval ![z, b] P
structure BoundedPolynomialMatrixData (D : IsHypersurfacePresentation) (a : complex_coordinate_condition D.n ℤ) (Y : ℕ) (G : transform_compatible D.n (Polynomial ℤ)) (q : Polynomial ℤ) (m : ℕ) : Prop where
  sz : 0 < m ∧ q.eval 0 ≠ 0 ∧ ∀ p ∈ insert q (Set.range fun i : _ × _ => G i.1 i.2), p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y
  exists_glued_residue_data : G.map (·.coeff 0) = q.coeff 0 • 1 ∧ G.map (·.coeff 1) = q.coeff 1 • 1 + (m * q.coeff 0) • ad D.L ℤ a
  aut : ∀ z : ℚ, Polynomial.aeval z q ≠ 0 → let α := (Polynomial.aeval z q)⁻¹ • G.map (Polynomial.aeval z)
    D.OrderedFamilyIso D α ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)} ∧ ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0 → α *ᵥ b = b
def hypersurface_size_condition_1 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : complex_coordinate_condition D.n ℤ) (B : ℕ), fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, BoundedPolynomialMatrixData D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ polynomial_ideal_point_set_condition N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0)
def finite_matrix_compatibility : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ V y (B κ : ℕ) (P : MvPolynomial (Fin D.n) ℚ), D.lie_subspace_compatible V y → finite_index_span_condition V B → P.totalDegree ≤ κ →
  (∃ a ∈ V, eval a P ≠ 0) → ∃ t : complex_coordinate_condition D.n ℤ, ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, ComplexVectorPairData D V t x ∧ eval (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) P ≠ 0 ∧ ∀ i, |t i| ≤ (B + κ + 2) ^ c
def reduction_finite_matrix_condition : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.lie_subspace_compatible U y → D.subalgebra_compatibility U B → conjugate_orbit_condition D U → 0 < M → 3 ∣ M →
  BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) (D.exists_common_valuation_denominator U) y ((B + M + 2) ^ c)
def prime_map_matrix_norm_bound : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ y U (B M : ℕ), D.SmallRangeSequence U y → D.subalgebra_compatibility U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) U y ((B + M + 2) ^ c)
def local_test_polynomial_differential_condition : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ y ∈ D.X, ∀ (η : ℝ) α (N : ℕ), 0 ≤ η → bounded_complex_family η ((S.C D).θ 3 y) → D.Hom D α → polynomial_ideal_point_set_condition N α →
  bounded_complex_family ((η + Real.log N + 2) ^ c) ((S.C D).θ 3 (aeval_eq_zero_iff_of_prime_relation α y))
def frobenius_lift_bifiltration_condition : Prop := ∀ (D : IsHypersurfacePresentation) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.CompatibleValuationFamily P c₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  ‖y‖ ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ Real.exp (-(Module.finrank ℚ k + η + 2) ^ c) ≤ ‖(S.C D).θ 3 y‖
def homogeneous_family_bijective_dense_condition : Prop := ∀ (D : IsHypersurfacePresentation) (ch : holds_after_finite_extension.HomogeneousConePresentation D) P (c₀ : ℝ), 0 < c₀ → ∃ c : ℕ, ∀ y k η, D.CompatibleValuationFamily P c₀ y → (S.C D).GeneratedFunctionAlgebra k y →
  (S.C D).arithmetic_point_condition k y η → let ρ := Real.exp (-(Module.finrank ℚ k + η + 2) ^ c)
  ∃ i₀, let F := fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ (ch.pt v)
    Metric.ball (ch.cd y) ρ ⊆ ch.Ω ∧ DifferentiableOn ℂ F (Metric.ball (ch.cd y) ρ) ∧ (∀ v ∈ Metric.ball (ch.cd y) ρ,
      (S.C D).θ 3 (ch.pt v) i₀ ≠ 0 ∧ ρ * ‖F v‖ ≤ 1) ∧ ∀ v, ρ * ‖v‖ ≤ ‖fderiv ℂ F (ch.cd y) v‖
def prime_polynomial_condition : Prop := ∀ (D : IsHypersurfacePresentation) (ch : holds_after_finite_extension.HomogeneousConePresentation D), ∃ c : ℕ, ∀ V y (B : ℕ), D.lie_subspace_compatible V y → finite_index_span_condition V B → ‖y‖ ≤ B →
  let ρ := Real.exp (-(B + 2) ^ c)
  ∃ (T : Matrix (Fin ch.N) (Fin (D.dyadic_quadratic_valuation_bound V y)) ℂ), (∀ v, ρ * ‖v‖ ≤ ‖T *ᵥ v‖ ∧ ρ * ‖T *ᵥ v‖ ≤ ‖v‖) ∧
    ∀ (ν : Fin (D.dyadic_quadratic_valuation_bound V y) → ℤ) (Q : ℕ), ‖ν‖ < ρ * Q → ∃ α N, D.Hom D α ∧ polynomial_ideal_point_set_condition N α ∧ Real.log N ≤ (B + Real.log Q + 2) ^ c ∧
      aeval_eq_zero_iff_of_prime_relation α y ∈ D.analytic_sequence_of_auxiliary_hypotheses V y ∧ ρ * ‖ch.cd (aeval_eq_zero_iff_of_prime_relation α y) - ch.cd y - T *ᵥ fun i => (ν i : ℂ) / Q‖ ≤ (‖ν‖ / Q) ^ 2
def absolute_value_height_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k η V (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → D.lie_subspace_compatible V y → D.subalgebra_compatibility V B →
  ∃ I : Fin (D.dyadic_quadratic_valuation_bound V y + 1) → _, ∀ j (Φ : MvPolynomial _ ℂ), Φ.IsHomogeneous j → (∀ α N, D.Hom D α → polynomial_ideal_point_set_condition N α →
    Real.log N ≤ (Module.finrank ℚ k + η + B + j + 2) ^ c → aeval_eq_zero_iff_of_prime_relation α y ∈ D.analytic_sequence_of_auxiliary_hypotheses V y → eval ((S.C D).θ 3 (aeval_eq_zero_iff_of_prime_relation α y) ∘ I) Φ = 0) → Φ = 0
def number_field_absolute_value_condition_17 : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.dyadic_quadratic_valuation_bound V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  D.lie_subspace_compatible V y → D.subalgebra_compatibility V B' → D.Hom D δ → polynomial_ideal_point_set_condition N δ → BoundedTranscendenceData D (D.norm_kronecker_eq_mul (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, BoundedAlgebraicInteger X (P.coeff μ)) ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aeval_eq_zero_iff_of_prime_relation δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ x)
      (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₁ (aeval_eq_zero_iff_of_prime_relation δ x))) (q i)) P = 0
def polynomial_valuation_condition_13 : Prop := indexed_box_principle fun D _ _ _ θ => ∀ V x δ i₀, D.lie_subspace_compatible V x → D.OrderedFamilyIso D δ → aeval_eq_zero_iff_of_prime_relation δ x = x → V.map δ.mulVecLin = V →
  (∀ a ∈ V, δ *ᵥ a = a → fib_100.centralizes_rational_vector D x a) → θ x i₀ ≠ 0 → ∃ I : Fin (D.dyadic_quadratic_valuation_bound V x) → _, nhds 0 ≤ (nhdsWithin x (D.analytic_sequence_of_auxiliary_hypotheses V x)).map
    fun y i => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i₀ y (I i) - SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i₀ (aeval_eq_zero_iff_of_prime_relation δ y) (I i)
def finite_matrix_bound_1 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k U t x (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → D.ultrafilter_bounded U y → D.subalgebra_compatibility U B → x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y →
  ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x → |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ B → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ (Module.finrank ℚ k + B + 2) ^ c ∧
    (S.C D).GeneratedFunctionAlgebra k' x ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → (S.C D).GaloisLevelCompatibility σ x x u' →
      ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i
def differential_polynomial_condition_1 : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → finite_matrix_compatibility → hypersurface_size_condition_1 → scaling_hypothesis → hypersurface_action_compatibility → reduction_finite_matrix_condition
def differential_polynomial_hypothesis : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → polynomial_differentiation_condition_1.valuation_frame_condition_3 → measure_continuity_condition_5 → finite_matrix_compatibility → differential_polynomial_condition_5 → prime_field_condition_10 → prime_map_matrix_norm_bound
def differential_polynomial_criterion_1 : Prop := polynomial_differentiation_condition_1.even_theta_size_condition S → polynomial_differentiation_condition_1.differential_valuation_condition_3 → local_test_polynomial_differential_condition S
def valuation_polynomial_condition : Prop := absolute_value_height_condition S → field_restriction_condition → local_test_polynomial_differential_condition S → W.galois_label_integrality_condition → differential_polynomial_condition_5 → number_field_absolute_value_condition_17 S
def polynomial_differential_hypothesis : Prop := reduction_finite_matrix_condition → hypersurface_size_condition_1 → number_field_absolute_value_condition_17 S → polynomial_valuation_condition_13 → polynomial_identity_condition_5 → common_denominator_and_conjugate_bounds → finite_matrix_bound_1 S → global_valuation_condition_1 S
end finite_scale_index.indexed_polynomial_row
