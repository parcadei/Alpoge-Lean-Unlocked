import P.PairingConditionOfAbsDetLe_M61201

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

section
variable (D : IsHypersurfacePresentation)
def deriv_div_sub_of_eigenvectors (y x : complex_coordinate_condition D.n ℝ) : ℝ := quadratic_forms_eq_sum_embeddings D y (x - y)
def lie_representation_of_adjoint_generation (x y : complex_coordinate_condition D.n ℝ) : ℝ := sum_100 D x * sum_100 D y / ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ 2
def commuting_span_involution_bound (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y x : complex_coordinate_condition D.n ℝ) : ℂ := f x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ k / √(sum_100 D y ^ k)
def ad_intertwine_mul_vec (g : transform_compatible D.n ℝ) (x : complex_coordinate_condition D.n ℝ) : ℂ := D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) x
def PositiveTraceInvolution (t : transform_compatible D.n ℝ) (y : complex_coordinate_condition D.n ℝ) : Prop := differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def local_function_measure_condition (y : complex_coordinate_condition D.n ℝ) (A : Set (complex_coordinate_condition D.n ℝ)) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def homogeneous_point_criterion_1 (P : ℕ → IsHypersurfacePresentation → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : IsHypersurfacePresentation, D.n ≤ n → P c D

def monomial_parameter_count_condition : Prop := ∀ (D₁ D : IsHypersurfacePresentation) g, theta_relation_ideal_1 D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, quadratic_forms_eq_sum_embeddings D (g *ᵥ y) (g *ᵥ v) = quadratic_forms_eq_sum_embeddings D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.DifferentiablePointGerm f ↔ D₁.DifferentiablePointGerm fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.affine_pullback_mem, (fun x => (j x)⁻¹) ∈ D₁.affine_pullback_mem ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * sum_100 D (g *ᵥ x) = sum_100 D₁ x ∧ ∀ y ∈ D₁.X,
    D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (differential_height_family_condition D h ↔ differential_height_family_condition D₁ h₁) ∧
      (h ∈ BoundedCentralizerWitness D ↔ h₁ ∈ BoundedCentralizerWitness D₁) ∧ (differential_height_family_condition D h → ∀ x ∈ D₁.X, ad_intertwine_mul_vec D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * ad_intertwine_mul_vec D₁ h₁ x)
def zilber_pink_height_conjecture : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, (∀ f, D.DifferentiablePointGerm f ↔ local_function_measure_condition D y D.X f) ∧ D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y = sum_100 D y ∧ (∀ x ∈ D.X,
  D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x = star (D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y) ∧ D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ≠ 0 ∧ deriv_div_sub_of_eigenvectors D y x = deriv_div_sub_of_eigenvectors D x y ∧ ∀ g, differential_height_family_condition D g →
    D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D (g *ᵥ y)) (g *ᵥ x) * ad_intertwine_mul_vec D g x * star (ad_intertwine_mul_vec D g y) = D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def prime_power_residue_ring : Prop := ∀ D : IsHypersurfacePresentation, IsClosed (BoundedCentralizerWitness D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ BoundedCentralizerWitness D) ∧
  (∀ g ∈ BoundedCentralizerWitness D, differential_height_family_condition D g ∧ g⁻¹ ∈ BoundedCentralizerWitness D ∧ ∀ h ∈ BoundedCentralizerWitness D, g * h ∈ BoundedCentralizerWitness D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.ProductFieldAutomorphism D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ BoundedCentralizerWitness D | deriv_div_sub_of_eigenvectors D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, differential_height_family_condition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, PositiveTraceInvolution D t y → ∀ O ∈ nhds (1 : transform_compatible D.n ℝ), ∀ᶠ l in nhds t, N.ProductFieldAutomorphism D l → l * l = 1 → ∃ u ∈ BoundedCentralizerWitness D ∩ O, l * u = u * t
def finite_fiber_closure : Prop := homogeneous_point_criterion_1 fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
  1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c ∧ (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c * quadratic_forms_eq_sum_embeddings D y v) ∧
  (∀ T : ℝ, (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ T * quadratic_forms_eq_sum_embeddings D y v) → 0 ≤ T → deriv_div_sub_of_eigenvectors D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (deriv_div_sub_of_eigenvectors D y x) ∧ quadratic_forms_eq_sum_embeddings D y y ≤ c ∧
  ∀ v w, quadratic_forms_eq_sum_embeddings D y (ad D.L ℝ v *ᵥ w) ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w ∧ (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w
structure ScaledLaurentMonomialData (c : ℕ) (D : IsHypersurfacePresentation) (t : transform_compatible D.n ℝ) (y : complex_coordinate_condition D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ)
    (χ : (Fin d → ℂ) → complex_coordinate_condition D.n ℝ) : Prop where
  mem_adjoin_iff_exists_preimage : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ ThetaLevelHypotheses D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * deriv_div_sub_of_eigenvectors D (χ a) (χ b) ∧
    deriv_div_sub_of_eigenvectors D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  exists_theta_mem_mul_with_smul_identity : χ 0 = y ∧ ∀ x ∈ ThetaLevelHypotheses D t, c * deriv_div_sub_of_eigenvectors D y x < 1 → x ∈ χ '' ball 0 1
  adj_100 : ∀ a ∈ ball 0 1, χ (-a) = N.exists_rational_intertwiner_of_weight_vanishing D y *ᵥ χ a
def scale_dominance_valuation_extension : Prop := homogeneous_point_criterion_1 fun c D => ∀ t y, PositiveTraceInvolution D t y → ∃ d ≤ differential_anticommutes_with_action D, (t = 1 → d = differential_anticommutes_with_action D) ∧ ∃ β χ, ScaledLaurentMonomialData c D t y (d := d) β χ
def differential_measure_condition : Prop := ∀ n (Q : transform_compatible n ℝ) (R : ℝ) (s : Finset (complex_coordinate_condition n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def differential_measure_condition_5 : Prop := zilber_pink_height_conjecture → finite_fiber_closure → scale_dominance_valuation_extension → analytic_lipschitz_on_inner_domain
def differential_growth_condition : Prop := homogeneous_point_criterion_1 fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (complex_coordinate_condition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ deriv_div_sub_of_eigenvectors D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ deriv_div_sub_of_eigenvectors D y y') →
    ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def derivative_integrability_condition : Prop := zilber_pink_height_conjecture → finite_fiber_closure → differential_measure_condition → differential_growth_condition
def adjoint_differential_measure_condition : Prop := valuation_derivation_principle fun c D X => ∀ (M Z : ℕ) y, WronskianValuationBounds D Z y → (∃ P : matrix_transformation_group D.n, ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y)) ^ c
def measure_comparison_hypotheses : Prop := zilber_pink_height_conjecture → finite_fiber_closure → differential_growth_condition → adjoint_differential_measure_condition → ArithmeticAnalyticParametrization

abbrev Mie_100 (n : ℕ) := Fin n → Fin n → ℝ
def lie_word_measure_condition (D : IsHypersurfacePresentation) (ν : Measure (Mie_100 D.n)) : Prop := ν (BoundedCentralizerWitness D)ᶜ = 0 ∧ (∀ h ∈ BoundedCentralizerWitness D, ν.map (fun g => (h * of g : transform_compatible D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def analytic_parameter_condition_1 : Prop := prime_power_residue_ring → ∀ D, ∃ ν, lie_word_measure_condition D ν
def field_integral_degree_bound_condition : Prop := ∀ D ν, lie_word_measure_condition D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : Mie_100 D.n => sum_100 D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def integral_degree_of_finite_fiber_closure : Prop := zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → differential_measure_condition → field_integral_degree_bound_condition
def polynomial_coefficient_condition_5 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def lift_residue_array (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℝ) : Prop := (∀ i, PositiveTraceInvolution D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def near_identity_common_image_bound : Prop := ∀ D t, lift_residue_array D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → transform_compatible D.n ℝ), (∀ i, u i ∈ BoundedCentralizerWitness D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' ThetaLevelHypotheses D (t i)) ∧ deriv_div_sub_of_eigenvectors D D.y₀ x ≤ C * ∑ i, deriv_div_sub_of_eigenvectors D D.y₀ (u i *ᵥ D.y₀)
def DifferentialWeierstrassCoordinates (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → transform_compatible D.n ℝ) → (ι → complex_coordinate_condition D.n ℝ → ℂ) → complex_coordinate_condition D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → complex_coordinate_condition D.n ℝ → ℂ), CentralizerChartConditions D t Ω η (1 / k) s l K →
    (∀ a, D.DifferentiablePointGerm (f a) ∧ ∀ y ∈ ThetaLevelHypotheses D (l a), isi_100 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, SubspaceDivisorData D r x y → x ∈ Ω) → P l f y
def differential_integral_estimate : Prop := ∀ D t η, lift_residue_array D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, DifferentialWeierstrassCoordinates D t η k (fun l f y => ∀ a b,
  ∀ x ∈ ThetaLevelHypotheses D (l a), ∀ x' ∈ ThetaLevelHypotheses D (l b), k ^ 2 * deriv_div_sub_of_eigenvectors D y x ≤ C → k ^ 2 * deriv_div_sub_of_eigenvectors D y x' ≤ C →
    ‖commuting_span_involution_bound D k (f a) y x - commuting_span_involution_bound D k (f b) y x'‖ ≤ ε) 0
def differential_measure_condition_15 : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → scale_dominance_valuation_extension → near_identity_common_image_bound → differential_integral_estimate
def valuation_power_relation_over_basis : Prop := ∀ D t η, lift_residue_array D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, DifferentialWeierstrassCoordinates D t η k (fun l f y => ∃ φ,
  local_function_measure_condition D y {x ∈ D.X | k * deriv_div_sub_of_eigenvectors D y x < R} φ ∧ ∀ x ∈ D.X, k * deriv_div_sub_of_eigenvectors D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ ThetaLevelHypotheses D (l a) → ‖commuting_span_involution_bound D k (f a) y x - φ x‖ ≤ ε) 1
def differential_measure_hypothesis : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → scale_dominance_valuation_extension → polynomial_coefficient_condition_5 → differential_integral_estimate → valuation_power_relation_over_basis
def integrability_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : Mie_100 D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.DifferentiablePointGerm u ∧ ∀ h ∈ BoundedCentralizerWitness D, isi_100 D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ BoundedCentralizerWitness D, Φ (h * g : transform_compatible D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = ad_intertwine_mul_vec D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      local_function_measure_condition D D.y₀ {x ∈ D.X | k * deriv_div_sub_of_eigenvectors D D.y₀ x < R} φ → (∀ g ∈ BoundedCentralizerWitness D, k * deriv_div_sub_of_eigenvectors D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : transform_compatible D.n ℝ) * ad_intertwine_mul_vec D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / ad_intertwine_mul_vec D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def differential_measure_criterion : Prop := zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → analytic_parameter_condition_1 → field_integral_degree_bound_condition → integrability_condition
def valuation_finiteness_condition : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → scale_dominance_valuation_extension → valuation_power_relation_over_basis → integrability_condition → saturated_subfield_valuation_obstruction

def g_of_lefschetz_and_symmetric_operators {n j : ℕ} (Q : transform_compatible n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def adjoint_span_continuation_condition : Prop := ∀ n j (Q S : transform_compatible n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  g_of_lefschetz_and_symmetric_operators Q B ^ 2 ≤ g_of_lefschetz_and_symmetric_operators (Q * S) B * g_of_lefschetz_and_symmetric_operators (Q * S⁻¹) B ∧ (g_of_lefschetz_and_symmetric_operators (Q * S) B * g_of_lefschetz_and_symmetric_operators (Q * S⁻¹) B ≤ g_of_lefschetz_and_symmetric_operators Q B ^ 2 → ∃ A : transform_compatible j ℝ, S * B = B * A)
def scaled_observable_preserves_invariant_tensors {n : ℕ} (Q : transform_compatible n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, g_of_lefschetz_and_symmetric_operators Q (B.1.map Int.cast)
def ReducedPeriodMatrixBounds : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : transform_compatible n ℝ, Q.PosDef → ∃ (P : matrix_transformation_group n) (χ : Fin n → ℝ), Monotone χ ∧
  SiegelGeometry.DifferentialHeightData c⁻¹ ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * scaled_observable_preserves_invariant_tensors Q j ∧
    scaled_observable_preserves_invariant_tensors Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : transform_compatible n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → scaled_observable_preserves_invariant_tensors Q' j ≤ T ^ j * scaled_observable_preserves_invariant_tensors Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        scaled_observable_preserves_invariant_tensors Q' j = g_of_lefschetz_and_symmetric_operators Q' ((SiegelGeometry.real_matrix_of_int P.1).submatrix id (Fin.castLE h)))
def iterate_continuity_condition : Prop := ∀ (D : IsHypersurfacePresentation) (t P : transform_compatible D.n ℝ), PositiveTraceInvolution D t D.y₀ → (∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, ScaledLaurentMonomialData c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * scaled_mul_mem_filtration D.L ℝ * B = 0 → (∃ A : transform_compatible j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability D.y₀) B ^ (-s : ℝ)
def analytic_continuity_of_continuation_and_residues : Prop := prime_power_residue_ring → adjoint_span_continuation_condition → iterate_continuity_condition
def measure_differentiability_condition : Prop := valuation_derivation_principle fun c D X => IsField (Algebra.adjoin ℚ (matrix_sequence_congruence D)) ∧ ∃ S : Set (transform_compatible D.n ℤ),
  (Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S) : Set (transform_compatible D.n ℚ)) = matrix_sequence_congruence D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    quadratic_forms_eq_sum_embeddings D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * quadratic_forms_eq_sum_embeddings D y v
def measure_regularity_condition_2 : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → scale_dominance_valuation_extension → ReducedPeriodMatrixBounds → iterate_continuity_condition → measure_differentiability_condition → polynomial_witness_bound

end finite_scale_index.polynomial_differentiation_condition_1
