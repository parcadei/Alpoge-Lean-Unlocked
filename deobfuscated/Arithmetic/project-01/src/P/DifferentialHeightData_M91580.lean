import P.ExistsPositiveTraceRatio_M58780
import P.SumPullbackEqOfBilinearFormEq_M47845
import P.ExistsIntegralCommutatorExpansion_M21339
import P.ExistsComputableThetaLevel_M87292

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex MvPolynomial
open finite_scale_index.analytic_on_complex_ball (local_parameter sum_100 has_normalized_inverse_data)

section
variable (D : IsHypersurfacePresentation)
def AdicLiftingConditions (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y
def finite_closure_of_mul_sub_mul (Γ : Subgroup (matrix_transformation_group D.n)) : Set (complex_coordinate_condition D.n ℝ → ℂ) := {f | ∃ k, D.DifferentiablePointGerm f ∧ AdicLiftingConditions D Γ k f ∧ has_normalized_inverse_data D k f}
def coordinate_expansion_condition (M : ℕ) (Λ : Subgroup (matrix_transformation_group D.n)) : Prop := Λ ≤ D.norm_kronecker_eq_mul M ∧ (Λ.subgroupOf (D.norm_kronecker_eq_mul M)).FiniteIndex
def DifferentialHeightData (M : ℕ) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.OrthogonalTripotentDecomposition M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def projection_inverse_identities (B₀ : DifferentialGeneratingSystem D.L D.y₀) (y : complex_coordinate_condition D.n ℝ) : Matrix (Fin D.n) (Fin (mollify_support_and_fderiv D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def common_zero_iff_of_span_eq {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def FinitelyGeneratedRelAlgClosedBase {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def coordinate_family_criterion (P : ∀ (D : IsHypersurfacePresentation) (_ : ℕ) (κ : Type) [Fintype κ], (complex_coordinate_condition D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def weighted_irreducibility_automorphism_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ (B₀ : DifferentialGeneratingSystem D.L D.y₀) (T : DifferentialGeneratingSystem D.L D.y₀ → complex_coordinate_condition D.n ℂ) (d : DifferentialGeneratingSystem D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (mollify_support_and_fderiv D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, IntegralDifferentialBasis D.L D.y₀ y (projection_inverse_identities D B₀ y) ∧
    IntegralDifferentialBasis D.L D.y₀ y (D.exi_101 y * of B₀ :) ∧ ‖d (D.exi_101 y * of B₀ :)‖ * sum_100 D y = 1 ∧
    ‖((projection_inverse_identities D B₀ y)ᴴ * scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ y).det‖ = c * sum_100 D y ∧ (∀ g : transform_compatible D.n ℂ, d (g * projection_inverse_identities D B₀ y :) = D.automorphy_factor_pow_ne_zero_and_continuous g y) ∧
    ∀ F, IntegralDifferentialBasis D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = projection_inverse_identities D B₀ y * u ∧ d F = u.det
def prime_field_condition_of_lie_extension : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → weighted_irreducibility_automorphism_condition
def differential_continuity_condition_36 : Prop := ∀ D : IsHypersurfacePresentation, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def differential_continuity_of_continuation : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → weighted_irreducibility_automorphism_condition → differential_continuity_condition_36
def analytic_differential_condition_7 : Prop := ∀ D : IsHypersurfacePresentation, (∀ g, D.DifferentiablePointGerm (D.automorphy_factor_pow_ne_zero_and_continuous g)) ∧ (∀ f, D.DifferentiablePointGerm f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, real_matrix_condition D.L D.y₀ γ → D.DifferentiablePointGerm fun y => f (arithmeticAction_1 γ y)) ∧
  ∀ (ι : Type) (f : ι → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.DifferentiablePointGerm (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.DifferentiablePointGerm fun y => ∑' i, f i y
def analytic_differential_of_prime_field_condition : Prop := weighted_irreducibility_automorphism_condition → differential_continuity_condition_36 → analytic_differential_condition_7
def exists_local_differentiable_parametrization : Prop := coordinate_family_criterion fun D _ _ _ θ _ => ∀ U y, D.lie_subspace_compatible U y → ∃ (r : ℝ) (Φ : (Fin (D.dyadic_quadratic_valuation_bound U y) → ℂ) → complex_coordinate_condition D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) ∧
  (∀ f, D.DifferentiablePointGerm f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.dyadic_quadratic_valuation_bound U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def analytic_extension_of_lie_trace : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → F.lie_trace_nondegeneracy → weighted_irreducibility_automorphism_condition → differential_continuity_condition_36 → exists_local_differentiable_parametrization

def finite_fiber_closure : Prop := ∀ D : IsHypersurfacePresentation, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * sum_100 D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.norm_kronecker_eq_mul 1,
  differential_continuity_condition.ClosedProjectiveEmbedding.FiniteScaleParameters D.X (fun γ : Γ => arithmeticAction_1 γ.1) (fun γ => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1)) (fun y => √(sum_100 D y)) fun y => 1 + ‖y‖
def finite_fiber_closure_of_canonical_heights : Prop := F.CanonicalHeights_1 → analytic_on_complex_ball.smooth_continuity_condition_2 → weighted_irreducibility_automorphism_condition → finite_fiber_closure
def exists_etale_chart_auxiliary (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) (h : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k
def exists_bounded_signed_level_realization : Prop := ∀ D : IsHypersurfacePresentation, ∀ Γ ≤ D.norm_kronecker_eq_mul 1, (∀ h ∈ D.affine_pullback_mem, ∀ᶠ k in Filter.atTop, exists_etale_chart_auxiliary D Γ k h ∈ D.affine_pullback_mem ∧
    AdicLiftingConditions D Γ k (exists_etale_chart_auxiliary D Γ k h) ∧ has_normalized_inverse_data D k (exists_etale_chart_auxiliary D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.affine_pullback_mem, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.affine_pullback_mem, h * Q ∈ D.affine_pullback_mem ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, exists_etale_chart_auxiliary D Γ (e * m) (h * Q) p ≠ 0)
def analytic_derivative_condition_107 : Prop := F.CanonicalHeights_1 → differential_continuity_condition_36 → analytic_differential_condition_7 → finite_fiber_closure → exists_bounded_signed_level_realization
def analytic_differential_condition_15 : Prop := ∀ D : IsHypersurfacePresentation, ∀ Γ ≤ D.norm_kronecker_eq_mul 1, finite_closure_of_mul_sub_mul D Γ ⊆ D.affine_pullback_mem ∧
  (∀ W, SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) W ↔ SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ mem_of_iterate_smul_relation Γ T → ∃ f ∈ finite_closure_of_mul_sub_mul D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def analytic_derivative_condition_26 : Prop := F.CanonicalHeights_1 → differential_continuity_condition_36 → analytic_differential_condition_7 → finite_fiber_closure → analytic_differential_condition_15
def valuation_of_canonical_heights_and_embedding : Prop := F.CanonicalHeights_1 → analytic_differential_condition_15 → bounded_relation_of_valuation_cover
def dehomogenization_coeff_spec_1 : Prop := ∀ D : IsHypersurfacePresentation, ∀ Γ ≤ D.norm_kronecker_eq_mul 1, ∀ W, Closed_1 D.L D.y₀ Γ W ↔ SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) W
def dehomogenization_spec_of_canonical_heights : Prop := F.CanonicalHeights_1 → weighted_irreducibility_automorphism_condition → analytic_differential_condition_7 → dehomogenization_coeff_spec_1

def signed_level_compact_cover_criterion : Prop := coordinate_family_criterion fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K
def field_continuity_condition : Prop := differential_continuity_condition_36 → signed_level_compact_cover_criterion
def analytic_derivation_condition_2 : Prop := indexed_box_principle fun D _ _ _ θ => ∀ U y, D.lie_subspace_compatible U y → FinitelyGeneratedRelAlgClosedBase (common_zero_iff_of_span_eq (fun _ => 1) θ (D.analytic_sequence_of_auxiliary_hypotheses U y)) (D.dyadic_quadratic_valuation_bound U y + 1)
def analytic_inverse_condition_1 : Prop := SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → F.lie_trace_nondegeneracy → alg_of_size_of_invariant_siegel_quot → analytic_derivation_condition_2
def intermediate_field_valuation_bound_6 : Prop := indexed_box_principle fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.affine_pullback_mem, DifferentialHeightData D M θ k → coordinate_expansion_condition D M Λ → AdicLiftingConditions D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def analytic_rank_condition : Prop := F.CanonicalHeights_1 → analytic_differential_condition_7 → finite_fiber_closure → intermediate_field_valuation_bound_6
def analytic_differential_condition_39 : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    FinitelyGeneratedRelAlgClosedBase ((· ∘ Sum.inl) '' S) n → FinitelyGeneratedRelAlgClosedBase S n
def paired_indices_of_signed_level_realization : Prop := ∀ D : IsHypersurfacePresentation, (∀ M, 0 < M → coordinate_expansion_condition D 1 (D.norm_kronecker_eq_mul M)) ∧ ∀ Γ, is_arithmetic_subgroup D.L D.y₀ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 ∧
  ∃ Λ ≤ Γ, coordinate_expansion_condition D 1 Λ ∧ coordinate_expansion_condition D 3 Λ ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def analytic_regularity_condition_10 : Prop := F.CanonicalHeights_1 → paired_indices_of_signed_level_realization
def period_tuple_condition : Prop := coordinate_family_criterion fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.affine_pullback_mem, DifferentialHeightData D M θ k → coordinate_expansion_condition D M Λ → AdicLiftingConditions D Λ (k * b) u → D.lie_subspace_compatible U y →
  let A := common_zero_iff_of_span_eq (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.analytic_sequence_of_auxiliary_hypotheses U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def period_tuple_condition_of_height_data : Prop := SiegelGeometry.zilber_pink_height_bound_1 → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.mv_polynomial_elimination_property → paired_indices_of_signed_level_realization → differential_continuity_condition_36 → analytic_differential_condition_7 → finite_fiber_closure → exists_local_differentiable_parametrization → signed_level_compact_cover_criterion → analytic_derivation_condition_2 → intermediate_field_valuation_bound_6 → analytic_differential_condition_39 → period_tuple_condition
def valuative_field_condition_2 : Prop := indexed_box_principle fun D M _ _ _ => ∀ Λ U y, coordinate_expansion_condition D M Λ → D.lie_subspace_compatible U y →
  SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) (mem_of_iterate_smul_relation Λ (D.analytic_sequence_of_auxiliary_hypotheses U y))
def valuative_condition_of_period_tuple : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → finite_fiber_closure → analytic_differential_condition_15 → period_tuple_condition → valuative_field_condition_2
def lattice_pair_integral_polynomial_condition_1 : Prop := ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L →
  is_arithmetic_subgroup L J₀ Γ → search_procedure_spec L J₀ Γ
def integral_polynomial_implication_and_descent : Prop := SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.complex_binary_matrix → SiegelGeometry.F.zilber_pink_height_bound_8 → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.BinaryPolynomial_1 → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.continuous_polynomial_condition_36 → alg_of_size_of_invariant_siegel_quot → bounded_relation_of_valuation_cover → paired_indices_of_signed_level_realization → analytic_differential_condition_7 →
  analytic_differential_condition_15 → dehomogenization_coeff_spec_1 → valuative_field_condition_2 → (absolute_value_hypothesis → lattice_pair_integral_polynomial_condition_1) ∧ subfield_descent

end finite_scale_index.RationalBoxApproximation
