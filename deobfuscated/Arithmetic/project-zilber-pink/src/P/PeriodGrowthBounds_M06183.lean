import P.ReductionBounds_M23102
import P.WeightedIrreducibilityBounds_M35247
import P.AdjointInvariantProjector_M89331
import P.FiniteRelationWitnesses_M03304
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.H NumberFieldPolynomials_5
open finite_scale_index.weight_submonoid hiding is_dependent_over_set
open PolynomialMethods.H (Le)
open PolynomialMethods.AdjointGeneratingTriple (FilteredCoefficientConditions EventuallyRingHom complex_coordinate_families_condition)
open SiegelGeometry.scalar_extension_condition_1 (polynomial_valuation_bound_3 eval_int_mv_polynomial)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition)
open scoped IntermediateField
abbrev polynomial_base := finite_scale_index.N.IntermediateFieldIntegrality_2.HeightGrowthBounds
def CyclotomicBaseField (R : ℕ) : Equ_100 := .adjoin ℚ {z | is_dependent_over_set R z}
def BoundedAdicLifting (K : Equ_100) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | polynomial_base K d ω}

def cyclotomic_lifting_and_integral_generator : Prop := ∀ R, ContainsSpecialLinear_1 R → BoundedAdicLifting (CyclotomicBaseField R) (A 9 R) ∧ IsGalois ℚ (CyclotomicBaseField R) ∧ (∀ z, is_dependent_over_set R z → polynomial_base (CyclotomicBaseField R) (R + 1).factorial z) ∧
  ∃ θ, is_dependent_over_set (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = CyclotomicBaseField R
def valuation_extension_condition_17 : Prop := ∀ R (f : Polynomial ℤ), ContainsSpecialLinear_1 R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (norm_sq_mul_pow_le_sum_of_squares fun h : large_prime_divisor_of_bounded_eval ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def polynomial_valuation_condition_23 : Prop := padic_representation_condition fun Ω _ _ N valuation_filtration_piece => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : Equ_100) (R d : ℕ), ContainsSpecialLinear_1 R → BoundedAdicLifting K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, polynomial_base K d (P.coeff ν) ∧ ∀ t r, polynomial_base K d ((Q t r).coeff ν)) →
  polynomial_base K d l → (∀ a, polynomial_base K d (Λ a) ∧ ∀ r, polynomial_base K d (valuation_filtration_piece.exists_glued_residue_data [a] (G (b r)))) → (∀ t, polynomial_base K d (valuation_filtration_piece.ev (G t))) → valuation_filtration_piece.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * valuation_filtration_piece.d a (G t) = ∑ r, aeval G (Q t r) * valuation_filtration_piece.d a (G (b r))) →
  (∀ w r, valuation_filtration_piece.exists_glued_residue_data w (G (b' r)) = l * (w.map Λ).prod * valuation_filtration_piece.exists_glued_residue_data w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : transform_compatible n ℂ) - of fun r s => valuation_filtration_piece.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, finite_scale_index.N.PolynomialExpressionBound K (valuation_filtration_piece.exists_nonsingular_derivative_matrix G M) (2 ^ (M + 2) ^ c)
def homogeneous_vanishing_of_flatness : Prop := padic_representation_condition fun Ω _ _ N valuation_filtration_piece => IsDomain Ω → valuation_filtration_piece.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, ContainsSpecialLinear_1 R →
  Fintype.card κ + N ≤ R → valuation_filtration_piece.ev (valuation_filtration_piece.wei_130 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → valuation_filtration_piece.Flat (c * e) (aeval φ P) → aeval φ P = 0
def bounded_integral_flat_relation : Prop := ∀ R K r, ContainsSpecialLinear_1 R → BoundedAdicLifting K R → r ≤ R → Le R 30 (norm_sq_mul_pow_le_sum_of_squares fun h : finite_scale_index.weight_submonoid.bounded_integral_flat_relation ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def coefficient_valuation_condition : Prop := ∀ R K N k, ContainsSpecialLinear_1 R → N + k ≤ R → Le R 30 (norm_sq_mul_pow_le_sum_of_squares fun h : finite_scale_index.weight_submonoid.coefficient_valuation_condition => h K N k)

def prime_ideal_condition_9 : Prop := ∀ (R N : ℕ) (J W : transform_compatible (N + 1) ℂ) (T : transform_compatible N ℂ), ContainsSpecialLinear_1 R → N < R → (∀ i j, is_dependent_over_set R (J i j)) → (∀ i, is_dependent_over_set R (W i 0)) → W.det ≠ 0 →
  J * W = W * eval_sum_elim_eq_algebra_map_mul 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : transform_compatible N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, is_dependent_over_set (A 30 R) (Λ a)) ∧ ∀ i j, is_dependent_over_set (A 30 R) ((W * eval_sum_elim_eq_algebra_map_mul 1 0 P) i j)
def PeriodGrowthBounds {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def siegel_family_number_field_valuation_condition : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, ContainsSpecialLinear_1 R → Fintype.card κ + Fintype.card τ ≤ R →
  bounded_automorphy_condition R Z → PeriodGrowthBounds Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def hypersurface_valuation_condition_3 : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, ContainsSpecialLinear_1 R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, GeneratedDegreeBound ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def normalized_differential_coordinate_relations {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (valuation_filtration_piece : finite_scale_index.weight_submonoid.PointedDifferentialAlgebra Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := valuation_filtration_piece.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * valuation_filtration_piece.d a (G t) = ∑ r, aeval G (Q t r) * valuation_filtration_piece.d a (G (b r))
def exists_zero_free_coordinate_polynomials : Prop := padic_representation_condition fun Ω _ _ N valuation_filtration_piece => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  ContainsSpecialLinear_1 R → Fintype.card ι + N + j < R → bounded_automorphy_condition R Z → PeriodGrowthBounds Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (valuation_filtration_piece.wei_130 (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, is_dependent_over_set R (valuation_filtration_piece.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → normalized_differential_coordinate_relations valuation_filtration_piece G b P Q →
  ∃ P' Q', (ZeroFreePolydisc (A 40 R) P' ∧ ∀ t r, ZeroFreePolydisc (A 40 R) (Q' t r)) ∧ normalized_differential_coordinate_relations valuation_filtration_piece G b P' Q'

def ideal_tuple_condition {n : ℕ} (K : Equ_100) (q : ℕ) (α g : transform_compatible n ℚ) : Prop := ∀ v (μ : ℂ), intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v → ∃ l, polynomial_base K q l ∧ intermediate_field_of_polynomial_hypotheses g *ᵥ v = l • v
def hypersurface_real_fiber (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : valued_polynomial_hypothesis ∧ D.complex_matrix_function_condition y => h.1 D y h.2
def bounded_coordinate_transform (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (K : Equ_100) (α : transform_compatible D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, DomainScaleBound D q g ∧ (aeval_preserves_congruence D g y = y ∧ ideal_tuple_condition K q α g) ∧ ∀ i j,
      O.valuation ((intermediate_field_of_polynomial_hypotheses g * (D.exi_101 y).map σ : transform_compatible D.n ℂ) i j) < 1 ∧ ((1 - (D.exi_101 y).map σ) * intermediate_field_of_polynomial_hypotheses g⁻¹ : transform_compatible D.n ℂ) i j ∈ O
def complexity_derivative_condition : Prop := ∀ D R y N₀, HeightGrowthBounds D R → FilteredCoefficientConditions D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ DomainScaleBound D q α) ∧ IteratedIdealBounds (A 80 R) α ∧
  hypersurface_real_fiber D y α ∧ Le R 80 (bounded_coordinate_transform D y (CyclotomicBaseField R) α N₀)
def bounded_hypersurface_condition_2 : Prop := ∀ D R, ∀ y ∈ D.X, HeightGrowthBounds D R → uniform_size_condition D 3 R → dependent_automorphy_entries ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  norm_bound_high_imaginary (fun h : finite_scale_index.H.bounded_hypersurface_condition_2 ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.exi_101 y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def coordinate_map_condition {κ : Type} (D : IsHypersurfacePresentation) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (c : HomogeneousConePresentation D) (k R : ℕ)
def integer_index (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, is_dependent_over_set R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * fib_100.exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) x ^ k = eval (C.θ 3 x) Q
def local_section_family (y : complex_coordinate_condition D.n ℝ) (α : transform_compatible D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ RationalBoxApproximation.DifferentialHeightData D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.OrthogonalTripotentDecomposition M k (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i))) ∧ bounded_automorphy_condition R (coordinate_map_condition D (C.θ M)) ∧ EventuallyRingHom R (C.θ M y) ∧ EventuallyRingHom R (C.θ 3 y) ∧ ∀ i,
    complex_coordinate_families_condition D (is_dependent_over_set R) k (C.θ M) (fun x j => exists_rational_intertwiner_of_weight_vanishing C i x ^ (k' - 1) * exists_rational_intertwiner_of_weight_vanishing C j x) ∧
    complex_coordinate_families_condition D (is_dependent_over_set R) k (C.θ M) fun x j => exists_rational_intertwiner_of_weight_vanishing C i x ^ (k' - 1) * sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C j) x
structure ControlledLocalParameters (ζ z : ℂ) (y : complex_coordinate_condition D.n ℝ) (α : transform_compatible D.n ℚ) : Prop where
  sd : HeightGrowthBounds D R ∧ FilteredCoefficientConditions D R y ∧ IteratedIdealBounds R α ∧ c.N + k + C.r 3 ≤ R
  exists_simultaneous_valuation_decomposition : chart_arithmetic_condition C c k ζ z ∧ integer_index C c k R z
  galois_valuation_estimate : hypersurface_real_fiber D y α
  filtered_coefficient_height_estimate : local_section_family C k R y α
end
def hypersurface_data : Prop := graded_presentation_condition fun _ C c k => ∀ R z ζ, integer_index C c k R z → complex_valuation_condition C ζ → CyclotomicBaseField R ≤ ℚ⟮ζ⟯ → chart_arithmetic_condition C c k ζ z
def mv_polynomial_valuation_condition : Prop := graded_presentation_condition fun D C c k => ∀ R ζ z y α, ControlledLocalParameters C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (valuation_filtration_piece : finite_scale_index.weight_submonoid.PointedDifferentialAlgebra Ω c.N)
  (τ : intertwining_condition D →ₐ[ℂ] Ω) (e : Ω) (K : Equ_100) (c₀ : ℕ) (t : Fin (C.r 3) → intertwining_condition D), IsDomain Ω ∧ valuation_filtration_piece.Loc ∧ e ≠ 0 ∧ (BoundedAdicLifting K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i) ∧ (∃ I, valuation_filtration_piece.ev (valuation_filtration_piece.wei_130 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → finite_scale_index.N.PolynomialExpressionBound K (valuation_filtration_piece.exists_nonsingular_derivative_matrix (fun i => e * τ (t i)) M ∪ valuation_filtration_piece.exists_nonsingular_derivative_matrix (fun f : {f : intertwining_condition D // ∃ g a, BoundedPolynomialData D q g ∧ (aeval_preserves_congruence D g y = y ∧
    ideal_tuple_condition (CyclotomicBaseField R) q α g) ∧ f.1 = z • map_polynomial_family_comp C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def number_field_absolute_value_condition_17 : Prop := graded_presentation_condition fun D C c k => ∀ R ζ z y α, ControlledLocalParameters C c k R ζ z y α → bounded_automorphy_condition R (coordinate_map_condition D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ polynomial_valuation_bound_3 p ((q + 2) ^ c₀) ∧ coefficient_condition_2 ((c.N + 1) * k + 1) p ∧ ∀ g, DomainScaleBound D q g →
    (aeval_preserves_congruence D g y = y ∧ ideal_tuple_condition (CyclotomicBaseField R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (n * (z * map_polynomial_family_comp C c k g a x)) = 0
variable (F : ℕ → ℕ)
def graded_family_bound {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (R : ℕ) : Prop := HeightGrowthBounds D R ∧ uniform_size_condition D 3 R ∧ is_dependent_over_set R (C.ζ 3) ∧ bounded_automorphy_condition R (coordinate_map_condition D (C.θ 3)) ∧ ∃ c k z y,
  RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ integer_index C c k R z ∧ FilteredCoefficientConditions D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → DomainScaleBound D q α → IteratedIdealBounds B α → local_section_family C k (F B) y α
def stabilizer_lift_compatibility : Prop := ∀ F, GradedFractionGenerators F → ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R, graded_family_bound F C R → PolynomialMethods.H.root_of_unity_condition (mem_succ_of_bounded_iteration F R) C
def graded_family_bound_of_height_growth : Prop := ∀ F, GradedFractionGenerators F → ∀ S, ExplicitInequalities_1 F S → multivariate_polynomial_condition_29.complex_matrix_function_condition F → AnalyticCoordinates.adjoint_projector_polynomial_family_condition F → AnalyticCoordinates.prime_field_principle F S → AnalyticCoordinates.coordinate_field_condition_of_cone_coeffs F S → AdjointGeneratingTriple.equivariant_valuation_condition (mem_succ_of_bounded_iteration F) →
  ∀ D R, HeightGrowthBounds D R → graded_family_bound (mem_succ_of_bounded_iteration^[3] F) (S.C D) (mem_succ_of_bounded_iteration^[3] F R)
def matrix_descent_1 : Prop := ∀ F (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R k, graded_family_bound F C R → (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) →
  ∃ ζ, is_dependent_over_set (A 1 R) ζ ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : finite_scale_index.H.matrix_descent_1 ∧ ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end PolynomialMethods.weight_submonoid
