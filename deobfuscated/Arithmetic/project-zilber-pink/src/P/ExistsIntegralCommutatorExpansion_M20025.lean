import P.FinitelyGeneratedRelAlgClosedBase_M36900
import P.NaturalScalarFamilyCondition_M44486
import P.PadicComplexValuation_M53575

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open Matrix MvPolynomial Classical
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition TaggedMatrixPreservation integral_matrix_candidates AnalyticLocalSection AnalyticParametrization exists_auxiliary_polynomial_degree_bound deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action bounded_complex_family BoundedArithmeticTheta)
open indexed_polynomial_row (ThetaOrbitSeparation is_weight_form Sig_100 uniform_number_field_property_2 coordinate_set_bound)

section
variable (D : IsHypersurfacePresentation) (M w : ℕ)
abbrev fin_succ_index := Fin (differential_anticommutes_with_action D + 1)
def directional_polynomial_function_condition (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (𝔇 : MvPolynomial (fin_succ_index D) ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (h : complex_coordinate_condition D.n ℝ → ℂ) : Prop := AnalyticParametrization D β ∧
  (∃ m, D.OrthogonalTripotentDecomposition M m h ∧ m + (w * (differential_anticommutes_with_action D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * exists_auxiliary_polynomial_degree_bound D β s y
def hat (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def BoundedProductRing : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.OrthogonalTripotentDecomposition M (w * k) f ∧ g = hat D k f}
variable {D}
def invariant_forms_submodule (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) : Submodule ℂ (BoundedProductRing D M w) := .span ℂ {r | ∃ f, is_weight_form D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def eval_inv_action (y : D.X) (t : ℂ) : BoundedProductRing D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (BoundedProductRing D M w).val
def fif_100 (r : BoundedProductRing D M w) (y : complex_coordinate_condition D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def compatible_derivation (y : D.X) (j : ℕ) : Ideal (BoundedProductRing D M w) := .span {r | valuation_neighborhood_condition D (fif_100 r) y j}
def exists_integral_commutator_expansion (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (i : fin_succ_index D) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y : fin_succ_index D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y)).det
end
variable (S : DerivationEmbeddingInvariance)
structure ScaledLaurentMonomialData (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (M w : ℕ) (Ξ : Finset (complex_coordinate_condition D.n ℝ)) (Y : ℝ) (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ)
    (𝔇 : MvPolynomial (fin_succ_index D) ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (h : complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ TaggedMatrixPreservation D 3 w z Δ ∧ integral_matrix_candidates D 3 w ((S.C D).θ 3) z ∧ AnalyticLocalSection D z Ξ Y s 𝔇
  matrix_condition_of_graded_generators : directional_polynomial_function_condition D 3 w s 𝔇 β h
  norm_kronecker_eq_mul : Sig_100 D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, bounded_complex_family Y (s b)
def BoundedTranscendenceData {D : IsHypersurfacePresentation} {M w : ℕ} (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (h : complex_coordinate_condition D.n ℝ → ℂ) (x : fin_succ_index D → BoundedProductRing D M w)
    (δ : fin_succ_index D → Derivation ℂ (BoundedProductRing D M w) (BoundedProductRing D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k, ∀ y ∈ D.X, fif_100 (δ i r) y = h y * exists_integral_commutator_expansion β s i k (fif_100 r) y
def field_tower_property (P : ℕ → ∀ (D : IsHypersurfacePresentation) (_ : Subgroup (matrix_transformation_group D.n)) (M w : ℕ), ℝ → MvPolynomial (fin_succ_index D) ℂ → (fin_succ_index D → BoundedProductRing D M w) →
    (fin_succ_index D → Derivation ℂ (BoundedProductRing D M w) (BoundedProductRing D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h → BoundedTranscendenceData s β h x δ → GradedDomain (invariant_forms_submodule M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def multivariate_polynomial_degree_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) M w, IsDomain (BoundedProductRing D M w) ∧ (∀ r : BoundedProductRing D M w, fif_100 r ∈ D.affine_pullback_mem) ∧ ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → BoundedProductRing D M w), (∀ k, v k ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.norm_kronecker_eq_mul 3, ∀ k r, r ∈ invariant_forms_submodule M w Γ k ↔ is_weight_form D Γ (w * k) (fif_100 r) ∧ r.1 = hat D k (fif_100 r)
def valuation_extension_neighborhood_principle : Prop := ∀ (D : IsHypersurfacePresentation) β, AnalyticParametrization D β → (∀ a f g (c : ℂ), D.DifferentiablePointGerm f → D.DifferentiablePointGerm g → D.DifferentiablePointGerm (deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f) ∧ ∀ y ∈ D.X,
    deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (f * g) y = f y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y + g y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) u y = c * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y + deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y) ∧ ∀ Γ ≤ D.norm_kronecker_eq_mul 3, ∀ w k s f i, (∀ j, is_weight_form D Γ w (s · j)) →
    is_weight_form D Γ (w * k) f → is_weight_form D Γ (w * (k + differential_anticommutes_with_action D) + 1) (exists_integral_commutator_expansion β s i k f)
def differential_valuation_polynomial_condition : Prop := ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h, ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, BoundedTranscendenceData s β h x δ ∧ GradedDomain (invariant_forms_submodule M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def valuation_neighborhood_iff_arithmetic_action : Prop := ∀ D : IsHypersurfacePresentation, (∀ β f, AnalyticParametrization D β → D.DifferentiablePointGerm f → ∀ y ∈ D.X, valuation_neighborhood_condition D f y 0 ∧ ∀ j,
    valuation_neighborhood_condition D f y (j + 1) ↔ f y = 0 ∧ ∀ a, valuation_neighborhood_condition D (deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f) y j) ∧ (∀ f, D.DifferentiablePointGerm f → ∀ y ∈ D.X, (∀ j, valuation_neighborhood_condition D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.norm_kronecker_eq_mul 3, ∀ k f, is_weight_form D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, valuation_neighborhood_condition D f (arithmeticAction_1 γ y) j ↔ valuation_neighborhood_condition D f y j
def polynomial_coordinate_descent : Prop := field_tower_property S fun _ D Γ M w _ 𝔇 x δ => GradedVanishingFiltration (invariant_forms_submodule M w Γ) x δ 𝔇 eval_inv_action compatible_derivation ∧ ∀ (r : BoundedProductRing D M w) y j, r ∈ compatible_derivation y j ↔ valuation_neighborhood_condition D (fif_100 r) y j
def dedekind_arithmetic_condition_68 : Prop := field_tower_property S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.lie_subspace_compatible U y₀ → (∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀, fif_100 (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (fin_succ_index D), J.card + D.dyadic_quadratic_valuation_bound U y₀ ≤ differential_anticommutes_with_action D ∧ ∀ k, ∀ g ∈ invariant_forms_submodule M w Γ k, (∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀, fif_100 g y = 0 ∧ ∀ i ∈ J, fif_100 (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀, fif_100 (δ i g) y = 0
def irreducibility_polynomial_measure_condition : Prop := field_tower_property S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ filtered_span_condition (invariant_forms_submodule M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def number_field_valuation_criterion : Prop := field_tower_property S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  invariant_forms_submodule M w Γ k ≤ Submodule.span ℂ {r ∈ invariant_forms_submodule M w Γ k | complex_scalar_tuple_condition x quadratic_form_smul_sub r}
def saturation_equivalence_for_tripotent_data : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h → ∀ h_loc_24292 ⊆ Ξ, ∀ d : ℕ, coordinate_set_bound D Γ h_loc_24292 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : BoundedProductRing D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ differential_anticommutes_with_action D * Y ^ c ∧
    ∀ r ∈ invariant_forms_submodule M w Γ k, Λ r = 0 → ∀ b ∈ h_loc_24292, valuation_neighborhood_condition D (fif_100 r) b j

def weierstrass_field_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h → ∀ h_loc_24292 ⊆ Ξ,
  ∀ (h_arg_11958 : Finset (complex_coordinate_condition D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ h_loc_24292, bounded_complex_family Y (s b)) → coordinate_set_bound D Γ h_loc_24292 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    is_weight_form D Γ (w * k) F ∧ (∀ b ∈ h_loc_24292, valuation_neighborhood_condition D F b (m * k)) ∧
    (∀ h_arg_3910 : Finset _, ↑h_arg_3910 ⊆ mem_of_iterate_smul_relation Γ h_arg_11958 → R ≤ h_arg_3910.card → uniform_number_field_property_2 D Γ Z h_arg_3910 → ∃ b ∈ h_arg_3910, ¬ valuation_neighborhood_condition D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ valuation_neighborhood_condition D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ is_weight_form D Γ (w * k') G ∧
      BoundedArithmeticTheta D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, valuation_neighborhood_condition D F y (i + j) → valuation_neighborhood_condition D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.OrthogonalTripotentDecomposition 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, valuation_neighborhood_condition D F b k → G b = 0)
def polynomial_growth_condition_38 : Prop := prime_power_window_extension_condition → intermediate_field_valuation_compatibility_1 → number_field_generation_of_filtered_span → trace_ratio_polynomial_relation_condition → number_field_analytic_bound_criterion → bounded_homogeneous_vanishing_form → multivariate_polynomial_degree_condition_1 → differential_valuation_polynomial_condition S → valuation_neighborhood_iff_arithmetic_action → polynomial_coordinate_descent S → irreducibility_polynomial_measure_condition S → number_field_valuation_criterion S → saturation_equivalence_for_tripotent_data S → idempotent_component_hom.parametric_polynomial_prime_condition → weierstrass_field_condition S
def subspace_divisor_intertwining_condition : Prop := ∀ (D₀ D : IsHypersurfacePresentation) n X Γ M (A : Finset (ThetaOrbitSeparation D₀ D)), valuative_differential_condition D₀ → indexed_polynomial_row.valuation_size_condition Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.norm_kronecker_eq_mul (M ^ 3), ∃ γ ∈ D.norm_kronecker_eq_mul M, α * pairing_condition_of_abs_det_le γ₀.1 = pairing_condition_of_abs_det_le γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ idempotent_component_hom.SubspaceDivisorData D₀ p E (M ^ 3), ∃ g ∈ idempotent_component_hom.SubspaceDivisorData D p E M, α * g₀ = g * α
def bounded_integral_lie_matrix_realization : Prop := ∀ D₀, polynomial_differentiation_condition_1.has_valuation_pullback_bounds D₀ → idempotent_component_hom.NaturalScalarFamilyCondition (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
  ∃ (r w : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), TaggedMatrixPreservation D 3 w z ((X + 2) ^ c) ∧ integral_matrix_candidates D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, AnalyticLocalSection D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ directional_polynomial_function_condition D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, bounded_presentation_embedding D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      idempotent_component_hom.Int_100 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def valuation_of_interpolation_and_differentiation : Prop := bounded_integral_lie_matrix_realization S → weierstrass_field_condition S → subspace_divisor_intertwining_condition → valuation_neighborhood_iff_arithmetic_action → idempotent_component_hom.annihilator_analytic_continuation → idempotent_component_hom.exists_vanishing_component_of_large_order S → idempotent_component_hom.polynomial_method_condition → polynomial_differentiation_condition_1.differential_valuation_condition_3 → indexed_polynomial_row.number_field_valuation_condition_101 S
def polynomial_comparison_condition_3 : Prop := bounded_integral_lie_matrix_realization S → weierstrass_field_condition S → subspace_divisor_intertwining_condition → valuation_neighborhood_iff_arithmetic_action → idempotent_component_hom.annihilator_analytic_continuation → idempotent_component_hom.exists_vanishing_component_of_large_order S → idempotent_component_hom.polynomial_method_condition → polynomial_differentiation_condition_1.differential_valuation_condition_3 → indexed_polynomial_row.differential_polynomial_condition_5 → indexed_polynomial_row.minimal_polynomial_prime_condition_2 S

end finite_scale_index.IntegralFieldExtensions_4
