import P.WeightedIrreducibilityBounds_M79516
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
import P.SiegelGeneratorStepCondition_M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le CommonFormallyEtaleHypersurfaceChart valuation_neighborhood_condition sum_sq_norm_inner_matrix_mul_vec_eq)
section
variable {D : IsHypersurfacePresentation} (s : HomogeneousMonomialCircuit)
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
def prime_ideal_condition_45 : Prop := substitution_valuation_extension_condition → bounded_finite_place_representatives → extension_compatibility_condition
def power_series_projection_bifiltration : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e _ => ∀ (R : Type) [CommRing R] (a : ScaledLaurentMonomialData e.s.N e.s.m R) (x : R →+* e.w.V) (Z : complex_coordinate_condition e.s.N e.w.V),
  a.AffineRelationSystem p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ Com_101 e.toHomogeneousMonomialCircuit a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, SelfAdjointLieProjection e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      RingBifiltration e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
def exists_unique_algebraic_coordinate_data : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => (∀ P : WittCoordinateLift e, P.AffineRelationSystem → ∃ k y E, ∀ M, LieRepresentationData M k P y E) ∧
  (∀ M k (P : WittCoordinateLift e) y E, Ari_100 p M → LieRepresentationData M k P y E →
    (∀ y' E', LieRepresentationData M k P y' E' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y ∧ E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E) ∧
    (∀ Q, CompatibleValuationFamily P Q → Q.AffineRelationSystem → ∃ y' E', LieRepresentationData M k Q y' E') ∧ ∀ j Q k' y' E', orbit_approximation (p ^ j) P Q → LieRepresentationData M k' Q y' E' →
      ∃ α ∈ finite_place_sum D j M (k' * k⁻¹), y' = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y ∧ E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = E) ∧
  ∀ (P : WittCoordinateLift e) h, AffineLieMorphism P h → (∀ M k y E, LieRepresentationData M k P y E → ZeroFreePolydisc e.toHomogeneousMonomialCircuit (h⁻¹ * E) 0 y) ∧ ∀ Z, WeightedIrreducibilityBounds e 1 Z →
    (∃ Q, AlgebraicCoordinateData P h Z Q) ∧ ∀ Q, AlgebraicCoordinateData P h Z Q → AffineLieMorphism Q (h * ex e.H Z) ∧ ∀ Q', AlgebraicCoordinateData P h Z Q' → RankedValueSpace.Eq Q Q'
def differential_valuation_and_theta_ratio : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ C p _} e _ => ∀ M k (P : WittCoordinateLift e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), Ari_100 p M →
  EtaleSolution P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, integral_matrix_polynomial_bound.SmoothCoordinateFrame c i f₀ → ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, CompatibleValuationFamily P Q →
      EtaleSolution Q c (ev.toRingHom.comp F) h' → LieRepresentationData M k Q y E → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def normalized_theta_ratio_evaluation : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ C p _} e _ => ∀ M k (P : WittCoordinateLift e) h y E Z w, Ari_100 p M → AffineLieMorphism P h → LieRepresentationData M k P y E → WeightedIrreducibilityBounds e 1 Z →
  BranchedFiberData e.toHomogeneousMonomialCircuit (h⁻¹ * E) Z w → ∃ i, integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧ ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → ∃ S : PowerSeries e.w.V,
    DifferentialTaylorMap (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      AlgebraicCoordinateData P h ((ev .X).1 • Z) Q → LieRepresentationData M k Q y' E' → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def prime_ideal_condition_34 : Prop := RankedValueSpace.prime_integral_condition → prime_integrality_condition → prime_integrality_condition_2 → zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_growth_condition → generic_fiberwise_relations_uniqueness → generic_fiberwise_taylor_realization → power_series_projection_bifiltration → analytic_polynomial_family_condition → exists_unique_algebraic_coordinate_data → differential_valuation_and_theta_ratio → normalized_theta_ratio_evaluation
def prime_power_series_coordinate_realization : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ Λ (P : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P), (AffineLieMorphism P (e.C Δ.h) → ∃ ev, Δ.power_series_evaluation_condition 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.power_series_evaluation_condition ρ U ev g → AffineLieMorphism U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, WeightedIrreducibilityBounds e 1 Z → AlgebraicCoordinateData U g Z Q → Z ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ →
    ∃ eval_sum_eq_zero_map g', Δ.power_series_evaluation_condition ρ Q eval_sum_eq_zero_map g') ∧ ∀ (B : ℕ) (eval_sum_eq_zero_map : _ →+* e.w.V), 0 < B → (∀ x, eval_sum_eq_zero_map (.C x) = e.ι x) →
      (∀ i, e.v.ν (eval_sum_eq_zero_map (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', wit_100 e.H e.μ Λ Z ∧ WeightedIrreducibilityBounds e B Z ∧ AlgebraicCoordinateData U g Z Q ∧ Δ.power_series_evaluation_condition ρ Q eval_sum_eq_zero_map g')
def prime_ideal_compatibility_1 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e _ => ∀ M k Λ (P : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P) ρ U ev g y E U' eval_sum_eq_zero_map g' y' E', Ari_100 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.power_series_evaluation_condition ρ U ev g → LieRepresentationData M k U y E → Δ.power_series_evaluation_condition ρ U' eval_sum_eq_zero_map g' → LieRepresentationData M k U' y' E' →
  (∀ S, fib_100.SubspaceDivisorData D M S → ConvexEquivariantParametrization e.toHomogeneousMonomialCircuit Λ (g⁻¹ * E) S → ConvexEquivariantParametrization e.toHomogeneousMonomialCircuit Λ (g'⁻¹ * E') S) ∧ ∀ κ f, CommonFormallyEtaleHypersurfaceChart C e.v M κ f →
    (∀ m, valuation_neighborhood_condition D f y m → hom_100 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, wit_100 e.H e.μ Λ Z → WeightedIrreducibilityBounds e B Z →
      AlgebraicCoordinateData U g Z Q → LieRepresentationData M k Q x F → hom_100 C e.v κ f x ≤ p ^ (-A)) → hom_100 C e.v κ f y' ≤ ρ ^ (A / B)
def prime_ideal_lifting_condition_7 : Prop := RankedValueSpace.prime_integral_condition → zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_polynomial_family_condition → exists_unique_algebraic_coordinate_data → differential_valuation_and_theta_ratio → normalized_theta_ratio_evaluation → prime_power_series_coordinate_realization → prime_ideal_compatibility_1
def arithmetic_double_action_transport : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : WittCoordinateLift e) h h' y E y' E' d α Z x F x' F', Ari_100 p M → AffineLieMorphism U h → AffineLieMorphism U' h' →
  LieRepresentationData M k U y E → LieRepresentationData M k' U' y' E' → integral_matrix_polynomial_bound.WeightedPullbackData D D d α → y' = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y → E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = E → WeightedIrreducibilityBounds e 2 Z → WeightedIrreducibilityBounds e 2 ((h'⁻¹ * h) *ᵥ Z) →
  AlgebraicCoordinateData U h Z Q → AlgebraicCoordinateData U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → LieRepresentationData M k Q x F → LieRepresentationData M k' Q' x' F' →
    ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ γ' ∈ D.norm_kronecker_eq_mul M, x' = arithmeticAction_1 γ' (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (arithmeticAction_1 γ x))
def prime_ideal_condition_35 : Prop := zero_free_polydisc_criterion → substitution_valuation_extension_condition → analytic_polynomial_family_condition → exists_unique_algebraic_coordinate_data → normalized_theta_ratio_evaluation → arithmetic_double_action_transport
def prime_ideal_reduction_condition_3 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 18)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e c => ∀ M k k' Λ (P P' : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ P') (r j a : ℕ) A U U' A' h_le_7084 h_le_7728 h_arg_5987
  h_arg_3186 g₁ g₂ g₃ g₄ y E y' E', Ari_100 p M → 0 < r → finite_feature_condition C e.v j a → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) A h_le_7084 g₁ → Δ.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U h_le_7728 g₂ →
  Δ'.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) U' h_arg_5987 g₃ → Δ'.power_series_evaluation_condition (p ^ (-1 / r : ℝ)) A' h_arg_3186 g₄ → orbit_approximation (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → LieRepresentationData M k A y E → LieRepresentationData M k' A' y' E' → ∀ κ f m, CommonFormallyEtaleHypersurfaceChart C e.v M κ f → valuation_neighborhood_condition D f y m →
    ∃ β ∈ finite_place_sum D j M (k * k'⁻¹), hom_100 C e.v κ f (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def prime_ideal_reduction_condition_1 : Prop := RankedValueSpace.prime_integral_condition → zero_free_polydisc_criterion → intermediate_field_valuation_condition_22 → exists_unique_algebraic_coordinate_data → prime_power_series_coordinate_realization → prime_ideal_compatibility_1 → arithmetic_double_action_transport → prime_ideal_reduction_condition_3
def theta_field_polynomial_of_even_theta_integrality : Prop := RankedValueSpace.prime_integral_condition → frobenius_lift_with_prescribed_matrix → prime_integrality_condition → zero_free_polydisc_criterion → polynomial_valuation_test_1 → analytic_substitution_hypothesis → local_bounded_lie_filtration_condition → intermediate_field_valuation_condition_22 → exists_unique_algebraic_coordinate_data → prime_power_series_coordinate_realization → prime_ideal_compatibility_1 → prime_ideal_reduction_condition_3 → finite_place_action_factorization → theta_field_polynomial_condition
end finite_scale_index.PadicLieComparison
