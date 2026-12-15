import P.AnalyticLocalSection_M20876
import P.SumPullbackEqOfBilinearFormEq_M47845
import P.ExistsIntegralCommutatorExpansion_M21339
import P.ContainsSpecialLinear_M76433
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms
open finite_scale_index.analytic_on_complex_ball (local_parameter)

structure IntegralMatrixAction (g : TranslatedThresholdFamily) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : GermExpressionBound g →* Matrix p p ℤ
  K : invariant_forms_submodule g → Matrix p p ℝ
  H : invariant_forms_submodule g → Matrix p p ℝ
  ana_103 : matrix_analytic_on ℝ K g.X ∧ matrix_analytic_on ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, matrix_directional_derivative ℝ H v w = H v * matrix_directional_derivative ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (projective_line_zero_count (ρ γ))ᵀ * H (act_on_analytic_coordinates γ v) * projective_line_zero_count (ρ γ) = H v
  scaled_span_pow_mul_mem : ∀ β, AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ matrix_point_compatibility, ∀ i j,
    |H (β u) i j| ≤ C * exists_integral_lift_of_integer u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * exists_integral_lift_of_integer u ^ c
structure HomogeneousConePresentation (D : IsHypersurfacePresentation) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → complex_coordinate_condition D.n ℝ
  cd : complex_coordinate_condition D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  ana_103 : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  integral_of_derivation_valuation_bounds : ∀ γ, real_matrix_condition D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (arithmeticAction_1 γ (pt v))) Ω
def cone_transform_condition {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (M : ℕ) (a : D.norm_kronecker_eq_mul M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.norm_kronecker_eq_mul M →* transform_compatible D.n ℤ)
    (LocalConjugateCompatibility IsTerm : transform_compatible D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (arithmeticAction_1 γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, LocalConjugateCompatibility.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ IsTerm.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def bounded_product_principle (P : ∀ (D : IsHypersurfacePresentation) (M : ℕ) (g : TranslatedThresholdFamily), (invariant_forms_submodule g → complex_coordinate_condition D.n ℝ) → (GermExpressionBound g → D.norm_kronecker_eq_mul M) → (transform_compatible D.n ℂ → upper_half_plane_relation g ℂ) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) (M : ℕ) a ρ LocalConjugateCompatibility IsTerm h₁ h₂, cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm →
    P D M ⟨Fin c.N, Fin D.n, D.norm_kronecker_eq_mul M, c.Ω, a, ρ, LocalConjugateCompatibility, IsTerm, D.exi_101 D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure Mat_100 (D : IsHypersurfacePresentation) (B : Set (complex_coordinate_condition D.n ℝ)) (Γ : Set (matrix_transformation_group D.n)) (U : RootCorootAxioms D.n) : Prop where
  eq_zero_of_mem_kernel : ∀ y ∈ B, D.ultrafilter_bounded U y ∧ B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrix_transformation_group D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : transform_compatible D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def differential_continuity_condition_36 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : HomogeneousConePresentation D, ∀ M, ∃ a ρ LocalConjugateCompatibility IsTerm, cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ IsTerm * LocalConjugateCompatibility = 1 ∧ D.exi_101 D.y₀ * D.exi_101 D.y₀ = D.exi_101 D.y₀
def differential_continuity_of_continuation : Prop := dedekind_valuation_condition_1 → Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → differential_continuity_condition_36
def arithmetic_family_specialization_condition : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) Γ,
  InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : IntegralMatrixAction g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def polynomial_specialization_of_degree_and_identity : Prop := dedekind_valuation_condition_1 → coordinate_field → differentiability_condition_46 → analytic_derivative_hypothesis_1 → differential_and_entire_of_lift → arithmetic_family_specialization_condition
def commutator_in_span_conjugate_differences : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) Γ,
  InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : IntegralMatrixAction g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (GermExpressionBound g)) (c : GermExpressionBound g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (projective_line_zero_count (R.ρ γ) * b * projective_line_zero_count (R.ρ γ⁻¹) - b)
def continuity_of_differential_and_specialization : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → arithmetic_family_specialization_condition → commutator_in_span_conjugate_differences
def adjoint_span_continuity_condition : Prop := bounded_product_principle fun D _ g pt π _ => ∃ R : IntegralMatrixAction g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def continuity_of_analytic_extension : Prop := analytic_on_complex_ball.analytic_curve_norm_growth_bound → adjoint_span_continuity_condition
def lattice_pair_integral_polynomial_condition : Prop := bounded_product_principle fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) Γ, InvariantPrincipalOpenData h S Γ → IsConnected S → ∃ U, Mat_100 D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def analytic_regularity_4 : Prop := differential_and_entire_of_lift → commutator_in_span_conjugate_differences → adjoint_span_continuity_condition → lattice_pair_integral_polynomial_condition
def polynomial_filtration_condition_2 : Prop := bounded_product_principle fun D _ g pt π ι => ∀ B (Γ : Subgroup (GermExpressionBound g)) U 𝔥 (E : Submodule ℂ (upper_half_plane_relation g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  Mat_100 D B ((fun γ => (π γ).1) '' Γ) U → is_matrix_lie_algebra 𝔥 → (∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.dyadic_quadratic_valuation_bound U (pt v) ≤ Module.finrank ℂ E
def adjoint_span_continuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) U y t₀, D.PowerSeriesIntegralModel y → t₀ ∈ ball (0 : ℂ) 1 → D.lie_subspace_compatible U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.analytic_sequence_of_auxiliary_hypotheses U (y t₀)) →
  D.lie_subspace_compatible U (y 0) ∧ D.dyadic_quadratic_valuation_bound U (y 0) = D.dyadic_quadratic_valuation_bound U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.analytic_sequence_of_auxiliary_hypotheses U (y 0)
def uniform_valuative_condition : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.affine_pullback_mem) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.DifferentiablePointGerm f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def uniform_valuation_of_binary_map : Prop := analytic_derivative_criterion → Lie.bounded_convex_lie_chart_laws → analytic_on_complex_ball.smooth_continuity_condition_2 → uniform_valuative_condition
def analytic_regularity_3 : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) (M k : ℕ) (f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M k (f i)) →
  D.OrthogonalTripotentDecomposition M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def analytic_continuity_condition_4 : Prop := N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → N.theta_locus_cardinality_criterion → F.CanonicalHeights_1 → analytic_on_complex_ball.smooth_continuity_condition_2 → uniform_valuative_condition → analytic_regularity_3
def UniformBounds_1 : Prop := bounded_product_principle fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : siegel_uniformization_1 g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' coordinate_locus D.X θ 𝒰 ∧
    (U.x = fun v => coe_div_eq_coeff_div θ c₀ 𝒰 (pt v)) ∧ FilteredValuationUnit U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, uniformization_ideal_condition U P) ∧
    ∀ v ∈ U.Ω, ∃ f : right_index_finset g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def uniform_bounds_of_derivative_and_valuation : Prop := special_linear_derivative_condition → analytic_differential_condition_12 → uniform_valuative_condition → UniformBounds_1
def arithmetic_polynomial_degree_condition_2 : Prop := ∀ (g : TranslatedThresholdFamily) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) P (f : right_index_finset g → m), uniformization_ideal_condition U P →
  ∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def analytic_extension_condition_79 : Prop := analytic_continuity_condition_12 → continuous_differential_condition → arithmetic_polynomial_degree_condition_2
def cocharacter_continuation_condition : Prop := bounded_product_principle fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯 (U : siegel_uniformization_1 g (Option κ)) P c₀
  (f : right_index_finset g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → uniformization_ideal_condition U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : LocalSiegelChart U v1, C.f = fun p => some (f p)
def continuous_chart_condition_2 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → is_compatible_lie_extension → N.analytic_matrix_condition_17 → N.zilber_pink_height_bound_13 → analytic_on_complex_ball.eventually_exists_automorphic_matrix → uniform_valuative_condition → analytic_regularity_3 → arithmetic_polynomial_degree_condition_2 → cocharacter_continuation_condition
def admissible_forms_of_analytic_hypotheses : Prop := differential_continuity_condition_36 → exists_local_siegel_curve_relations → local_period_chart_of_vacuum_relations → analytic_section_of_local_period_chart → bounded_hypersurface_condition_2 → lattice_pair_integral_polynomial_condition → polynomial_filtration_condition_2 → adjoint_span_continuation_condition → UniformBounds_1 → cocharacter_continuation_condition → holds_for_admissible_forms
def adjoint_span_continuity_hypothesis : Prop := differential_continuity_condition_36 → uniform_valuative_condition → analytic_differential_condition_12 → analytic_continuation_condition_13 → analytic_continuity_condition_12 → lattice_pair_integral_polynomial_condition → UniformBounds_1 → local_approximation_bound
def valuation_of_canonical_heights_and_embedding : Prop := F.CanonicalHeights_1 → analytic_on_complex_ball.ClosedProjectiveEmbedding → bounded_relation_of_valuation_cover

end finite_scale_index.holds_after_finite_extension
