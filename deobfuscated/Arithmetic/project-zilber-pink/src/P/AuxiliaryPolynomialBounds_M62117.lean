import P.WeightedIrreducibilityBounds_M35247

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)
open polynomial_differentiation_condition_1 (FilteredRationalSection Sig_100 Span)
open analytic_matrix_data (RationalAndLocalMatrixData ScaledLaurentMonomialData AnalyticParametrization rational_transform_condition_1 admissible_transform conjugate_point_condition analytic_coordinate_value analytic_at_point)
variable (F : ℕ → ℕ)

def AuxiliaryPolynomialBounds (D : IsHypersurfacePresentation) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : Sym_100.SeparatingFormFamily D.L D.y₀ g m,
  (∀ i, IteratedIdealBounds b (c.ρ i)) ∧ (∀ i, IteratedIdealBounds b (c.z i)) ∧ ∀ i, is_dependent_over_set b (c.t i)
def bounded_field_extension_criterion : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → AuxiliaryPolynomialBounds D (F R) ∨
  ∃ D' ι, HeightGrowthBounds D' (F R) ∧ valuative_differential_condition D' ∧ IteratedIdealBounds (F R) ι ∧ bounded_presentation_embedding D D' ι (F R) (F R) ∧ pairing_eq_zero_of_dot_eq_zero F D' (F R)
def field_extension_bound_of_auxiliary_polynomials : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → AuxiliaryPolynomialBounds D R → bounded_field_extension_condition F D R

def polynomial_vanishing_condition_16 : Prop := ∀ D R e, HeightGrowthBounds D R → admissible_transform D e → ∀ i j, is_dependent_over_set (F R) (e i j)
def eventually_constant_of_local_scaling : Prop := ∀ (D : IsHypersurfacePresentation) α u a, ∀ c ∈ D.X, rational_matrix_point_condition D c α → analytic_at_point D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (aeval_eq_zero_iff_of_prime_relation α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def sized_presentation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → AnalyticParametrization M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, HomogeneousEliminationData (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, analytic_at_point D (θ' · i) x') → HomogeneousEliminationData (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → complex_coordinate_condition D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ analytic_at_point D J x' ∧ (∀ i, analytic_at_point D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def polynomial_spectrum_condition : Prop := indexed_derivation_family_condition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), Ari_100 M B →
  w + r + j + Fintype.card κ ≤ B → ProjectiveThetaUniformization D M w η → Val F D B η → (∀ i, D.OrthogonalTripotentDecomposition M (w * j) (f · i)) → auxiliary_matrix_minor D (w * j) f → Val F D B f →
    complex_coordinate_families_condition D (is_dependent_over_set (F^[9] B)) j η f
def complex_tuple_arithmetic_condition : Prop := indexed_derivation_family_condition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), Ari_100 M B → w + r ≤ B → ProjectiveThetaUniformization D M w η → Val F D B η → ∀ γ ∈ D.norm_kronecker_eq_mul 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, is_dependent_over_set (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ w (η · i) y = (A *ᵥ η y) i
def recursive_degree_bound_1 (D : IsHypersurfacePresentation) (M w : ℕ) {r : ℕ} (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := AnalyticParametrization M w η ∧ ‖η D.y₀‖ = 1
def base_change_compatibility_transfer : Prop := indexed_derivation_family_condition F fun D R => BaseChangeCompatibility F D (ProjectiveThetaUniformization D) R → BaseChangeCompatibility (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) D (recursive_degree_bound_1 D) R

def trace_determinant_and_coordinate_identities : Prop := ∀ (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), valuative_differential_condition H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ
def auxiliary_polynomial_specialization_condition : Prop := ∀ (H D : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, HeightGrowthBounds H R → HeightGrowthBounds D R → valuative_differential_condition H → Ari_100 M R → IteratedIdealBounds R φ → dependent_automorphy_entries ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * exists_positive_trace_ratio φ = 0 → exists_positive_trace_ratio φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, Sig_100 H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ' * φ = φ * inv_height_bound_iff_mul_mem γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → inv_height_bound_iff_mul_mem γ' *ᵥ t = t
def polynomial_coordinate_hypothesis_2 : Prop := field_tower_derivation_property fun D D' α z M' R => ∃ Γ q k, Sig_100 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.DifferentiablePointGerm G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.OrthogonalTripotentDecomposition M' (q * w) f → FilteredRationalSection D Γ 1 (k * w) fun y => G y ^ w * f (exists_positive_trace_ratio α *ᵥ y + z)
def polynomial_coordinates_of_base_change : Prop := weighted_valuation_extension_condition_2 F → auxiliary_polynomial_specialization_condition F → (∀ D R, HeightGrowthBounds D R → BaseChangeCompatibility F D (recursive_degree_bound_1 D) R) → polynomial_coordinate_hypothesis_2 (mem_succ_of_bounded_iteration F)
def smooth_continuity_condition_2 : Prop := indexed_derivation_family_condition F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), Ari_100 M B → w + r ≤ B → AnalyticParametrization M w θ → Val F D B θ →
  bounded_automorphy_condition (F^[9] B) fun p => ∃ y ∈ D.X, HomogeneousEliminationData (θ y) p
def joint_value_automorphy_bound : Prop := polynomial_coordinate_hypothesis_2 F → smooth_continuity_condition_2 F → field_tower_derivation_property fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), FilteredSectionBounds F D R → Ari_100 M R →
  w + r + w' + r' ≤ R → AnalyticParametrization M w θ → AnalyticParametrization M' w' θ' → Val F D R θ → Val F D' R θ' → bounded_automorphy_condition (mem_succ_of_bounded_iteration F R) (joint_value_condition D.X θ fun y => θ' (exists_positive_trace_ratio α *ᵥ y + z))

def differential_polynomial_reduction : Prop := analytic_matrix_data.holds_in_bounded_towers fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, rational_matrix_point_condition D c α → admissible_transform D e → 0 < N →
  3 ∣ N → AnalyticParametrization N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → HomogeneousEliminationData (σ ∘ η c) (η c) → conjugate_coordinate_condition_1 σ η →
  complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a θ) → complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a (analytic_coordinate_value D α k θ)) →
    conjugate_point_condition σ fun d => K.theta_pair_condition d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.theta_pair_condition d (k * a) η (t • η)
def conjugate_point_of_theta_level : Prop := indexed_derivation_family_condition F fun D R => BaseChangeCompatibility F D (recursive_degree_bound_1 D) R → ∀ K Y, WeightedIrreducibilityBounds F Y R → ∀ B ≥ R, ∀ N, Ari_100 N B → ∀ σ, ThetaLevelHypotheses (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F) B) σ →
  conjugate_point_condition σ (PairedRepresentationBounds (D := D) K Y N)
def square_corner_polynomial_condition : Prop := ∀ D R, HeightGrowthBounds D R → FilteredSectionBounds F D R ∧ BaseChangeCompatibility F D (recursive_degree_bound_1 D) R
def polynomial_valuation_lifting : Prop := GradedFractionGenerators F → bounded_field_extension_criterion F → field_extension_bound_of_auxiliary_polynomials F → subfield_valuation_hypothesis_1 F → theta_number_field_differential_condition F → weighted_valuation_extension_condition_2 F → valuation_reduction_principle F →
  (∀ G, GradedFractionGenerators G → (theta_number_field_differential_condition G → prime_power_valuation_comparison G) ∧ (valuation_reduction_principle G → measure_continuity_condition_5 G) ∧ intermediate_field_valuation_condition_22 G ∧ annihilator_analytic_continuation G ∧ base_change_compatibility_transfer G) → square_corner_polynomial_condition (mem_succ_of_bounded_iteration^[9] F)
def rational_witness_intermediate_field_matrix_cond : Prop := GradedFractionGenerators F → analytic_matrix_data.splitting_analytic_polynomial_bound → analytic_matrix_data.monic_division_continuity_condition → square_corner_polynomial_condition F → weighted_valuation_extension_condition_2 F → auxiliary_polynomial_specialization_condition F →
  (∀ G, GradedFractionGenerators G → polynomial_coordinates_of_base_change G ∧ smooth_continuity_condition_2 G ∧ joint_value_automorphy_bound G ∧ conjugate_point_of_theta_level G ∧ small_integral_dedekind_field_condition G) → intermediate_field_valuation_extension_condition_2 (mem_succ_of_bounded_iteration^[9] F)

end PolynomialMethods.AdjointGeneratingTriple
