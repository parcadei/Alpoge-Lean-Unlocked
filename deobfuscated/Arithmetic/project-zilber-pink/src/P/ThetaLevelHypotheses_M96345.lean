import P.SplitInvariantFrameMono_M93253
import P.InvariantSiegelFamily_M57658

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.matrix_coordinate_polynomial
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials ScaledLaurentMonomialData PeriodIsogenyData admissible_real_coordinates)

section
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (q : ℕ)
def local_approximation_bound (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.ValuationIntegralityCriterion V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def NondegenerateThetaFrame (y y' : T.X) : Prop := m.WittCoordinateLift V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def ThetaLevelHypotheses (Φ : InvariantTensorStabilizer T) (τ : determinant_product_equations T) : Prop := ∀ i, CompatibleRingLift V (τ (Φ (m.z i))) ∧ ∀ j, WeightedIrreducibilityBounds V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def IsRationalIsomorphismWithDenominators {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def WronskianValuationBounds (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.ideal_tuple_condition j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
def valuation_orbit_relation (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def parametrized_analytic_family_condition (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∀ N : ℕ, ∃ a ∈ AffineLieMorphism T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def valuation_polynomial_condition_6 : Prop := bounded_product_principle fun T m V p => ∀ (E : Finset T.G) Y, WronskianValuationBounds m V Y → (∀ y ∈ Y, m.WittCoordinateLift V y ∧ ∀ β ∈ E, NondegenerateThetaFrame m V p y (β • y)) →
  ∃ w, m.ValuationIntegralityCriterion V w ∧ (∀ β ∈ E, local_approximation_bound m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def valuation_polynomial_condition_7 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), PolynomialGrowthFiltration K L N → satisfies_local_ideal_condition K w π → compatible_level_coordinates K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def matrix_extension_condition_4 : Prop := bounded_product_principle fun T m V p => ∀ w, m.ValuationIntegralityCriterion V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.ideal_tuple_condition j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.algebraic_relation_of_cofinite_specializations V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def analytic_polynomial_condition_29 : Prop := bounded_product_principle fun T m V p => ∀ 𝓗, IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, local_approximation_bound m V p β w → parametrized_analytic_family_condition m p (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (local_approximation_bound m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', local_approximation_bound m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ valuation_orbit_relation (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ) γ w w'
def analyticity_condition : Prop := exists_adjoint_weight_projector → weighted_residue_transform → product_locus_dimension_bound_1 → multivariate_polynomial_condition_14 → ControlledDifferentialFactorization → valuation_polynomial_condition_7 → matrix_extension_condition_4 → analytic_polynomial_bound_condition_1 → number_field_minpoly_condition_3 → analytic_polynomial_condition_29
def exists_valuation_one_multiplier : Prop := bounded_product_principle fun T m V p => ∀ β w, local_approximation_bound m V p β w → parametrized_analytic_family_condition m p (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ),
  s.1 ∈ Alg_100 ∧ Int_100 s β Φ ∧ T.ideal_tuple_condition j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, valuation_relation_condition m V y I τ → V.valuation (T.ev y e) = 1 → power_series_evaluation_condition m V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ) y ∧ m.WittCoordinateLift V (s • β • y) ∧ ThetaLevelHypotheses m V p Φ τ
def polynomial_valuation_condition_46 : Prop := exists_adjoint_weight_projector → weighted_residue_transform → signed_level_compact_cover_criterion → ratio_data_of_finite_fiber_images → analytic_polynomial_bound_condition_1 → intermediate_field_valuation_condition_2 → exists_valuation_one_multiplier
def exists_nonmember_of_valuation_one : Prop := bounded_product_principle fun T m V p => ∀ 𝓗, IsRationalIsomorphismWithDenominators m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ exists_alg_equiv_of_fixed_values β m.Γ), local_approximation_bound m V p β w →
  T.ideal_tuple_condition j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.ideal_tuple_condition j' h.1 ∧ h ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ y, m.WittCoordinateLift V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ NondegenerateThetaFrame m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, NondegenerateThetaFrame m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def polynomial_valuation_bound_29 : Prop := intermediate_field_valuation_condition_2 → intermediate_field_valuation_bound_7 → valuation_polynomial_condition_6 → analytic_polynomial_condition_29 → exists_valuation_one_multiplier → exists_nonmember_of_valuation_one
def valuation_polynomial_bound_5 : Prop := bounded_product_principle fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → preserves_product_and_polynomial m V (.zpowers η) →
  preserves_product_and_polynomial m V (.zpowers η') → Int_100 s δ Φ → s • δ • x = x → valuation_relation_condition m V x I τ → m.cartier_image_condition Alg_100 x → section_coordinate_condition V p σ → induced_specialization m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ exists_alg_equiv_of_fixed_values η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → NondegenerateThetaFrame m V p (η • x) (η' • x) ∧ (Int_100 s' β Φ' →
    valuation_relation_condition m V (η • x) I' τ' → m.WittCoordinateLift V (s' • β • η • x) → ThetaLevelHypotheses m V p Φ' τ' → BoundedProductRing m V Φ' ⊥ (η • x) → ThetaLevelHypotheses m V p Φ τ ∧ BoundedProductRing m V Φ ⊥ x)
def polynomial_valuation_compatibility : Prop := exists_adjoint_weight_projector → parabolic_automorphism_condition → ratio_data_of_finite_fiber_images → valued_extension_condition_9 → intermediate_field_valuation_condition_2 → valuation_polynomial_bound_5
def valuation_polynomial_transfer_1 : Prop := bounded_product_principle fun T m V p => ∀ s g Φ x I τ w, Int_100 s g Φ → valuation_relation_condition m V x I τ → m.WittCoordinateLift V (s • g • x) → ThetaLevelHypotheses m V p Φ τ → DifferentialHeightData m V τ w →
  local_approximation_bound m V p g w ∧ (monodromy_comparison_condition m V p s g Φ x I τ → BoundedProductRing m V Φ ⊥ x → parametrized_analytic_family_condition m p (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.ideal_tuple_condition j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → power_series_evaluation_condition m V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) y →
      m.WittCoordinateLift V (s • g • y) ∧ BoundedProductRing m V Φ (m.Γ ⊓ exists_alg_equiv_of_fixed_values g m.Γ) y)
def polynomial_valuation_hypothesis_3 : Prop := exists_adjoint_weight_projector → weighted_residue_transform → ratio_data_of_finite_fiber_images → number_field_minpoly_condition_3 → valued_extension_condition_9 → compatible_ring_lift_of_mul_pow → intermediate_field_valuation_condition_2 → valuation_polynomial_transfer_1

def period_comparison_family (D : IsHypersurfacePresentation) (p M : ℕ) (δ : transform_compatible D.n ℚ) : Set (transform_compatible D.n ℚ) :=
  {β | WeightedPullbackData D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ WeightedPullbackData D D d η ∧ WeightedPullbackData D D d η' ∧ β * η = η' * δ}
def valuation_presentation_condition : Prop := ∀ D c 𝔱 M, ContainsSpecialLinear_1 D c 𝔱 → 0 < M → 3 ∣ M → holds_after_finite_extension fun p v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ → δ ∈ period_comparison_family D p M δ ∧
  ∃ S : Finset (transform_compatible D.n ℚ), S.card < 2 * p ^ mollify_support_and_fderiv D.L D.y₀ ∧ ∀ β ∈ period_comparison_family D p M δ, ∃ t ∈ S, t ∈ period_comparison_family D p M δ ∧ ∃ γ ∈ D.norm_kronecker_eq_mul M, β = t * pairing_condition_of_abs_det_le γ.1
def valuation_polynomial_estimate_7 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, section_coordinate_condition V p σ
def prime_minpoly_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), EventuallyRingHom fun _ v => ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v C y → admissible_real_coordinates v C (trdeg_of_independent_coordinate_polynomials α y)
variable {p : ℕ} (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization)
def theta_ratio_frobenius_congruence (y y' : complex_coordinate_condition D.n ℝ) : Prop := ∃ i, ScaledLaurentMonomialData v C i y ∧ ScaledLaurentMonomialData v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure HomogeneousIsogenyWitness (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, PeriodIsogenyData v C h y) ∧ ∀ y, PeriodIsogenyData v C h y → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
    theta_ratio_frobenius_congruence v C y (trdeg_of_independent_coordinate_polynomials (o.mat δ * pairing_condition_of_abs_det_le γ.1) y) ∧ ∀ β ∈ period_comparison_family D p 3 (o.mat δ), theta_ratio_frobenius_congruence v C y (trdeg_of_independent_coordinate_polynomials β y) → ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (o.mat δ * pairing_condition_of_abs_det_le γ.1)
  trace_span_of_paired_scalars : integral_matrix_polynomial_bound.Stab v C 1 {β | ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (o.mat δ * pairing_condition_of_abs_det_le γ.1)}
  prime_valuation_of_adic_lifting : ∀ s Φ y I τ, Int_100 s δ Φ → valuation_relation_condition m v.V y I τ → (∃ u : ZeroFreePolydisc T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.WittCoordinateLift v.V (t • δ • y) ∧
    ∀ i, WeightedIrreducibilityBounds v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C (o.mat δ) (o.pr y)
def theta_transform_condition : Prop := universal_height_condition fun _ C c 𝔱 M _ o m => M = 3 → holds_after_finite_extension fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → HomogeneousIsogenyWitness v C o m δ
def valuation_chart_of_theta_level_hypotheses : Prop := fib_100.integer_exponent_data → galois_level_hom_compatibility → exists_adjoint_weight_projector → ratio_data_of_finite_fiber_images → intermediate_field_valuation_condition_10 → intermediate_field_valuation_condition_2 → valuation_polynomial_condition_6 → analytic_polynomial_condition_29 → exists_valuation_one_multiplier → exists_nonmember_of_valuation_one → valuation_polynomial_bound_5 → valuation_polynomial_transfer_1 → valuation_presentation_condition → valuation_polynomial_estimate_7 → prime_minpoly_condition_2 → valuation_one_subgroup_domain_condition → unit_valuation_locus_realization → parametrization_local_height_condition →
  parametrization_local_field_condition → repeated_block_matrix → kernel_vector_polynomial_valuation_condition → valuative_polynomial_bound_1 → mv_polynomial_valuation_criterion → valuation_polynomial_of_uniformization
def theta_transform_of_level_hypotheses : Prop := fib_100.integer_exponent_data → fib_100.polynomial_approximation_condition → galois_level_hom_compatibility → polynomial_family_property_1 → exists_adjoint_weight_projector → weighted_residue_transform → parabolic_automorphism_condition → ratio_data_of_finite_fiber_images → polynomial_boundedness → intermediate_field_valuation_condition_10 → differential_height_valuation_condition → intermediate_field_valuation_condition_2 → analytic_polynomial_bound_condition_1 → ring_lift_and_power_comparison_condition → analytic_polynomial_condition_29 → exists_nonmember_of_valuation_one → valuation_polynomial_transfer_1 → valuation_presentation_condition →
  valuation_polynomial_of_uniformization → unit_valuation_locus_realization → parametrization_local_height_condition → parametrization_local_field_condition → repeated_block_matrix → kernel_vector_polynomial_valuation_condition → valuative_polynomial_bound_1 → even_theta_relations_condition_1 → local_polynomial_valuation_condition → polynomial_valuation_condition_13 → theta_transform_condition

end finite_scale_index.matrix_coordinate_polynomial
