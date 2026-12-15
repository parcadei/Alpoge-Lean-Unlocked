import P.BoundedProjectionData_M33457
import P.GradedWittAction_M80413
import P.PeriodLatticeTransform_M23627

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal exists_intermediate_field_with_indep_generators)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)

def coordinate_family_criterion (P : ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ], (complex_coordinate_condition D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => θ y i) → P D κ θ 𝒯 k
def valuative_matrix_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → arithmeticAction_1 γ y ∈ a.set →
  ‖arithmeticAction_1 γ y‖ ≤ C * (1 + ‖y‖)
def polynomial_identity_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → complex_coordinate_condition D.n ℝ → ℂ) (a : D.CompactDomainData), 0 < M →
  (∀ i, D.OrthogonalTripotentDecomposition M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def valuation_extension_property_33 : Prop := polynomial_identity_condition_5 → valuative_matrix_condition_2 → theta_exponential_bounds
def valuation_degree_condition : Prop := F.CanonicalHeights_1 → finite_matrix_condition_43 → valuative_matrix_condition_2 → theta_exponential_bounds → polynomial_condition_over_number_field
def summable_orbit_majorant_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ (e : ℕ) (u : D.norm_kronecker_eq_mul 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, sum_100 D (arithmeticAction_1 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def exists_locus_preserving_involution : Prop := ∀ (D : IsHypersurfacePresentation) U y₁, D.lie_subspace_compatible U y₁ → ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, ∃ t, differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, t *ᵥ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁
def analytic_chart_action_and_jacobian_identity : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) t, differential_height_family_condition D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.automorphy_factor_pow_ne_zero_and_continuous (t.map ofReal) (c.pt v) = 1
def exists_complementary_rank_minor {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {s i ρ ρ' : ℕ} (g : Fin ρ → transform_compatible D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ') (z : BoundedProjectionData s → BoundedProjectionData c.N) (μ : LabelledRowArray s i) : BoundedProjectionData s → ℂ :=
  Sum.elim (fun a w => D.automorphy_factor_pow_ne_zero_and_continuous (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def integer_matrix_family_condition : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) U y₁, D.lie_subspace_compatible U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → transform_compatible D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, ∑ a, b a * D.automorphy_factor_pow_ne_zero_and_continuous (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, ∃ t, differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁) → 1 ≤ x →
      (∀ j, projection_growth_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖exists_auxiliary_polynomial_degree_bound A (exists_complementary_rank_minor c g P σ z) w‖ ^ 2 ≤ C * sum_100 D y * x ^ e
def number_field_valuation_bound : Prop := coordinate_family_criterion fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3,
  theta_family_height D θ 𝒯 y * ((1 + ‖arithmeticAction_1 γ y‖) * (1 + ‖θ y‖ ^ 2 * sum_100 D y ^ k)) ^ c ≤ C
def chart_jacobian_lower_bound : Prop := coordinate_family_criterion fun D κ _ θ 𝒯 _ => ∀ (c : HomogeneousConePresentation D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, differential_height_family_condition D t →
  r = ε * theta_family_height D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def normalized_witness_ratio_conditions : Prop := coordinate_family_criterion fun D κ _ θ 𝒯 _ => ∀ (c : HomogeneousConePresentation D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, differential_height_family_condition D t →
  ∃ (α : transform_compatible D.n ℚ) (i₀ : κ), BoundedPolynomialData D q α ∧ (∀ j, ‖exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (v : BoundedProjectionData s → BoundedProjectionData c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, projection_growth_bound A i (fun w' => exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, projection_growth_bound A i (fun w' => v w' j - v₁ j) w x') ∧ theta_family_height D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def algebraic_dependence_condition_2 : Prop := indexed_box_principle fun D _ κ _ θ => ∀ (c : HomogeneousConePresentation D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (exists_intermediate_field_with_indep_generators θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ x = u) → exists_intermediate_field_with_indep_generators θ c₀ (c.pt (ψ u)) = u
def automorphy_relation_extension : Prop := indexed_box_principle fun D _ κ _ θ => ∀ (c : HomogeneousConePresentation D) s (η : κ → ℂ) (I : Fin s → κ) (z : BoundedProjectionData s → BoundedProjectionData c.N) c₁, ∀ p ∈ D.X, GaloisRigidEquations η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → FilteredRationalSection η I (fun w => exists_intermediate_field_with_indep_generators θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.lie_subspace_compatible U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.analytic_sequence_of_auxiliary_hypotheses U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → transform_compatible D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.automorphy_factor_pow_ne_zero_and_continuous (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U p, ∑ a, b a * D.automorphy_factor_pow_ne_zero_and_continuous (g a) x = 0
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (M : ℕ) {a : ℕ} (𝒜 : Fin a → transform_compatible D.n ℚ)
def weight_pairing_of_twisted_conjugacy (c₀ : Fin (C.r M)) (x : complex_coordinate_condition D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) fun j => exists_intermediate_field_with_indep_generators (C.θ 3) j.2.1 (aeval_preserves_congruence D (𝒜 j.1) x) j.2.2
def Sig_100 : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, BoundedPolynomialData D q (𝒜 i) ∧ BoundedPolynomialData D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ δ ∈ D.norm_kronecker_eq_mul 3, 𝒜 i * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem δ * 𝒜 i
end
def analytic_differential_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → Sig_100 M 𝒜) ∧ ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i
def number_field_prime_condition_16 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M a (𝒜 : Fin a → transform_compatible D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, Sig_100 M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.GaloisLevelCompatibility σ x x' u → ConjugatePeriodLattice M (u M) 1 → ∀ c₀ j, σ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x' j
def multivariate_polynomial_condition_14 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M a (𝒜 : Fin a → transform_compatible D.n ℚ) c₀, Sig_100 M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ upper_half_plane_quadruple (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p))) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p j)
def theta_congruence_up_to_sign : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ CoprimeTripleSequence C x O → C.θ M x c₀ ≠ 0 → C.θ M (arithmeticAction_1 γ x) c₀ ≠ 0 →
    (∀ b, exists_intermediate_field_with_indep_generators (C.θ M) c₀ x b ∈ O ∧ O.valuation (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ x) b - exists_intermediate_field_with_indep_generators (C.θ M) c₀ x b) < 1) → γ ∈ D.norm_kronecker_eq_mul M
def theta_integrality_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M a (𝒜 : Fin a → transform_compatible D.n ℚ), Sig_100 M 𝒜 → ∃ c : ℕ,
  ∀ y (k : Equ_100) [NumberField k] (R : ℝ), C.GeneratedFunctionAlgebra k y → measure_regular_on C k y R → ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : Equ_100) (_ : NumberField k'), (∀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j ∈ k') ∧
      is_admissible_matrix.galois_equivariant_correspondence_growth.field_height_constant k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def uniform_weight_pairing_certificate : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ Sig_100 M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ GaloisRigidEquations (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    weighted_section_coordinate_bound (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def absolute_value_of_comparison_and_extension : Prop := intermediate_field_analytic_condition_1 → analytic_mv_polynomial_condition → polynomial_atlas_analytic_regularity → holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.uniform_valuative_condition → analytic_on_complex_ball.smooth_continuity_condition_2 → analytic_on_complex_ball.analytic_matrix_hypothesis → F.CanonicalHeights_1 → is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion → summable_orbit_majorant_condition → analytic_chart_action_and_jacobian_identity → integer_matrix_family_condition → number_field_valuation_bound → normalized_witness_ratio_conditions →
  algebraic_dependence_condition_2 → automorphy_relation_extension → analytic_differential_condition_3 → multivariate_polynomial_condition_14 → uniform_weight_pairing_certificate
def number_field_valuation_condition_10 : Prop := is_admissible_matrix.paired_orbit_test_and_nontriviality → is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22 → MatrixSubmoduleGeometry.binary_cubic_value_1 → projection_valuation_condition → uniform_weight_pairing_certificate → multivariate_polynomial_condition_14 → theta_integrality_condition → ∀ S, even_theta_relations_valuation_condition S

end finite_scale_index.Z
