import P.AuxiliaryPolynomialBounds_M96979
import P.AevalPreservesCongruence_M08948

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
variable {g : TranslatedThresholdFamily} {D : IsHypersurfacePresentation}
structure HasComplexityBound (g : TranslatedThresholdFamily) where
  c : ℂ
  R : ℝ
  β : ℂ → invariant_forms_submodule g
def HasComplexityBound.projective_chart_valuation_estimate (a : HasComplexityBound g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def HasComplexityBound.aeval_preserves_congruence (γ : GermExpressionBound g) (a : HasComplexityBound g) : HasComplexityBound g := ⟨a.c, a.R, act_on_analytic_coordinates γ ∘ a.β⟩
def SplitLieQuotient (a b : HasComplexityBound g) : Prop := a.projective_chart_valuation_estimate ∧ b.projective_chart_valuation_estimate ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def bounded_orbit_chart_condition : Prop := ∃ C : ℕ, ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ) (ρ Y : ℝ), InvariantPrincipalOpenData h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → hol_101 h b o) → eval o Δ ≠ 0 →
  (homogeneous_pullback_vanishing h b o).Finite → (homogeneous_pullback_vanishing h b o).Nonempty → complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : HasComplexityBound g) (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.aeval_preserves_congruence γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates γ q.1
def minor_function_space : Prop := ∀ (g : TranslatedThresholdFamily) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (conjugate_point_condition g (Option d) e))
  (Γ : Subgroup (GermExpressionBound g)) (X r : ℝ) (y : d → ℂ), InvariantPrincipalOpenData h S Γ → bounded_orbit_condition X S Γ → (∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) h ≠ 0) →
  (∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings r y u, q) ∈ S → ∃ β, PolynomialIdentityWitness S r y β ∧ β u = q) ∧
    ∀ β, PolynomialIdentityWitness S r y β → (∀ β', PolynomialIdentityWitness S r y β' → ∀ γ ∈ Γ, β' I = exists_rational_matrix_polynomials γ (β I) → ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials T (β u)
def analytic_differential_hypothesis_2 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y ∈ D.X, (D.exists_exponential_summability y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.norm_kronecker_eq_mul 3, Eqv D κ (arithmeticAction_1 γ y) (arithmeticAction_1 γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y → has_normalized_inverse_data (B ^ c) γ.1 ∧ has_normalized_inverse_data (B ^ c) (γ⁻¹).1
def siegel_family_polynomial_condition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), Isr_100 4 (T - 1) →
  (∀ n : ℕ, has_normalized_inverse_data (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def analytic_derivative_hypothesis_2 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → complex_coordinate_condition D.n ℝ) (T : D.norm_kronecker_eq_mul 3), Set.MapsTo β matrix_point_compatibility D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) matrix_point_compatibility → 0 < m → ConjugatePeriodLattice 4 T.1.1 1 → (∀ u ∈ matrix_point_compatibility, β (u + m) = arithmeticAction_1 T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, TwoPointTestFunction D β b) ∧ (plane_map_condition D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (arithmeticAction_1 T.1 (β I)) ∧
    ∀ b, TwoPointTestFunction D β b → Eqv D ((m + 2) ^ c) (β I) b
def paired_representation_derivative_condition : Prop := F.CanonicalHeights_1 → holds_after_finite_extension.differential_continuity_condition_36 → local_valuation_condition_5 → analytic_differential_hypothesis_2 → siegel_family_polynomial_condition → analytic_derivative_hypothesis_2
def etale_solution_span_pow {n : ℕ} (y : transform_compatible n ℤ) : transform_compatible n ℝ := y.map Int.cast
def real_span_of_lattice {n : ℕ} (Λ : Set (transform_compatible n ℤ)) : Submodule ℝ (transform_compatible n ℝ) := Submodule.span ℝ (etale_solution_span_pow '' Λ)
def DomainScaleBound (a b : complex_coordinate_condition D.n ℝ) : Module.End ℝ (transform_compatible D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (transform_compatible n ℝ)) (Λ : Set (transform_compatible n ℤ)) : Prop := ∀ y ∈ real_span_of_lattice Λ, φ y ∈ real_span_of_lattice Λ
section
variable {G : Type} [Group G]
def PositiveTraceInvolution (σ σ' : G →* D.norm_kronecker_eq_mul 3) (Λ : Set (transform_compatible D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure Inv_100 (ρ : Bool → G →* D.norm_kronecker_eq_mul 3) (𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => arithmeticAction_1 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, ConjugatePeriodLattice 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, PositiveTraceInvolution (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (DomainScaleBound (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, arithmeticAction_1 (ρ false γ).1 Z = Z) ∧ ∀ Λ, PositiveTraceInvolution (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (DomainScaleBound (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.norm_kronecker_eq_mul 3) (v : transform_compatible D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ x, (∀ γ, DomainScaleBound (arithmeticAction_1 (σ γ).1 x) (arithmeticAction_1 (σ γ).1 x) (etale_solution_span_pow v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def HomogeneousMonomialCircuit (σ : G →* D.norm_kronecker_eq_mul 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, has_normalized_inverse_data B (σ a).1.1 ∧ has_normalized_inverse_data B (σ a)⁻¹.1.1
end
def exists_prime_support_log_norm_le {d e : Type} (R : IntegralFieldRealization D g) (S : Set (conjugate_point_condition g d e)) : Set (Bool → complex_coordinate_condition D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def commute_or_bounded_common_multiple (R : IntegralFieldRealization D g) (Γ : Subgroup (GermExpressionBound g)) (j : Bool) : Γ →* D.norm_kronecker_eq_mul 3 := (R.ρ j).comp Γ.subtype
def even_theta_parameter_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e)) Γ,
  InvariantPrincipalOpenData h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1) → Inv_100 (commute_or_bounded_common_multiple R Γ) (exists_prime_support_log_norm_le R S)
def even_theta_of_differential_hypotheses : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.lie_normalizer_reduction_2 → F.continuous_polynomial_condition_36 → F.card_common_zeros_le_of_not_dvd → holds_after_finite_extension.differential_continuity_condition_36 → analytic_on_complex_ball.analytic_curve_norm_growth_bound → holds_after_finite_extension.arithmetic_family_specialization_condition → auxiliary_polynomial_valuation_comparison → even_theta_parameter_criterion
def paired_action_criterion (P : ∀ (D : IsHypersurfacePresentation) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.norm_kronecker_eq_mul 3) → Set (Bool → complex_coordinate_condition D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, Inv_100 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def prime_power_residue_ring : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → transform_compatible n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → group_map_condition y → 2 ≤ B → (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data (B ^ (k + 1)) (y γ)) →
  ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ φ : transform_compatible n ℤ →+ transform_compatible n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ IsFractionFieldImage K c fun γ => φ (y γ) = 0
def polynomial_relation_condition_16 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.norm_kronecker_eq_mul 3) (A : Set G) (y : transform_compatible D.n ℤ) (B : ℝ), 2 ≤ B →
  has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B → HomogeneousMonomialCircuit σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, GeneratedSublattice A k γ → has_normalized_inverse_data ((B ^ c) ^ (k + 1)) (o γ) ∧ HomogeneousMonomialCircuit σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, GeneratedSublattice A c (w i)) ∧ LinearIndependent ℝ (fun i => etale_solution_span_pow (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, etale_solution_span_pow (o γ) ∈ real_span_of_lattice (Set.range (o ∘ w))
def modular_matrix_condition_3 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U y N v, D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → has_normalized_inverse_data (N * B ^ c) v) ∧
  (∀ x, DomainScaleBound x x (etale_solution_span_pow v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a ∈ derivation_residue_set U) ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.HomogeneousMetricData (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def finite_variable_polynomial_degree_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → transform_compatible D.n ℤ) (B : ℝ), D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, has_normalized_inverse_data B (x i)) → LinearIndependent ℝ (fun i => etale_solution_span_pow (x i)) → Stab (DomainScaleBound y y) (Set.range x) →
  (∀ z ∈ real_span_of_lattice (Set.range x), Commute z (etale_solution_span_pow v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (pow_100 l (x i)) (pow_100 l v)) → l ∣ m
def analytic_local_constraints : Prop := paired_action_criterion fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.lie_subspace_compatible U (s false) → D.HomogeneousMetricData U N v → (N : ℝ) ≤ B → HomogeneousMonomialCircuit (ρ false) A B →
  (HomogeneousMonomialCircuit (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, pow_100 l (ρ true γ * (ρ false γ)⁻¹).1.1 * pow_100 l v = v' * pow_100 l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, has_normalized_inverse_data B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (pow_100 l (ρ false (γ * T * γ⁻¹)).1.1) (pow_100 l v)) → l ∣ m
def analytic_local_constraints_of_degree_bounds : Prop := F.CanonicalHeights_1 → analytic_differential_hypothesis_2 → siegel_family_polynomial_condition → polynomial_relation_condition_16 → finite_variable_polynomial_degree_condition → analytic_local_constraints
def number_field_polynomial_height_condition_6 : Prop := paired_action_criterion fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), root_coordinate_condition D U (s false) → D.HomogeneousMetricData U N v →
  Core (ρ false) v (s false) → root_coordinate_condition D U' (τ false) → D.subalgebra_compatibility U' N' → (N' : ℝ) ≤ B → D.lie_subspace_compatible U' (s false) → projective_point_field_condition D (s false) (B ^ c)
def polynomial_height_from_coefficient_norm : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.lie_normalizer_reduction_2 → F.small_range_lie_subspace_laws → modular_matrix_condition_3 → minimal_prime_count_and_generator_bounds → number_field_polynomial_height_condition_6
def differentiability_condition_2 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ z : transform_compatible D.n ℝ, ∃ F : Bool → transform_compatible D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (DomainScaleBound y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (has_normalized_inverse_data μ z → ∀ b, has_normalized_inverse_data (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, has_normalized_inverse_data μ (f b)) → has_normalized_inverse_data (B ^ c * μ) (DomainScaleBound y y z))
def differential_reduction_polynomial_criterion : Prop := paired_action_criterion fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, HomogeneousMonomialCircuit (ρ false) A B → has_normalized_inverse_data B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  DomainScaleBound (τ false) (τ false) (etale_solution_span_pow v) = 0 → η * B ^ c ≤ 1 → (∀ γ, GeneratedSublattice A c γ →
    has_normalized_inverse_data η (DomainScaleBound (arithmeticAction_1 (ρ false γ).1 (τ false)) (arithmeticAction_1 (ρ false γ).1 (τ false)) (etale_solution_span_pow v))) → ∀ τ' ∈ 𝒯, DomainScaleBound (τ' false) (τ' false) (etale_solution_span_pow v) = 0
def polynomial_derivative_condition : Prop := F.CanonicalHeights_1 → SiegelGeometry.weighted_degree_sequence_condition.polynomial_expansion_property_2 → polynomial_relation_condition_16 → differential_reduction_polynomial_criterion
structure PairedRepresentationBounds (c₀ : ℕ) (R : IntegralFieldRealization D g) (Γ : Subgroup (GermExpressionBound g)) (𝒯 : Set (Bool → complex_coordinate_condition D.n ℝ)) (A : Set Γ) (a : HasComplexityBound g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  pro_100 : Inv_100 (commute_or_bounded_common_multiple R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.aeval_preserves_congruence γ.1)
  pairing_bound_of_geometric_decay : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.BoundedCoefficientFamily (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def analytic_matrix_condition_17 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) k (a : HasComplexityBound g), a.projective_chart_valuation_estimate →
  (∀ b, ArithmeticHypotheses SplitLieQuotient k a b → b.projective_chart_valuation_estimate ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (GermExpressionBound g)) (A : Set Γ) m γ, (∀ δ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.aeval_preserves_congruence δ.1)) → GeneratedSublattice A m γ → ArithmeticHypotheses SplitLieQuotient (m * (k + 1) + 1) a (a.aeval_preserves_congruence γ.1)
def analytic_matrix_of_differential_hypotheses : Prop := local_valuation_condition_5 → analytic_differential_hypothesis_2 → analytic_matrix_condition_17
def uniform_transform_bound_3 : Prop := ∀ (D : IsHypersurfacePresentation) c₀, ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) Γ 𝒯 A a (Y : ℝ), PairedRepresentationBounds c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), root_coordinate_condition D U (τ false) ∧ D.subalgebra_compatibility U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.lie_subspace_compatible U (τ' false)
def differential_relation_condition_2 : Prop := F.lie_trace_nondegeneracy → SiegelGeometry.weighted_degree_sequence_condition.aeval_congruence_differentiability_condition → analytic_differential_hypothesis_2 → analytic_matrix_condition_17 → modular_matrix_condition_3 → differentiability_condition_2 → differential_reduction_polynomial_criterion → uniform_transform_bound_3
def local_analytic_polynomial_condition : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.continuous_polynomial_condition_36 → holds_after_finite_extension.differential_extension_condition_2 → SiegelGeometry.weighted_degree_sequence_condition.analytic_derivative_condition_6 → SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3 → local_valuation_condition_5 → bounded_orbit_chart_condition → minor_function_space → analytic_differential_hypothesis_2 → analytic_derivative_hypothesis_2 → even_theta_parameter_criterion → prime_power_residue_ring → polynomial_relation_condition_16 → modular_matrix_condition_3 →
  analytic_local_constraints → number_field_polynomial_height_condition_6 → analytic_matrix_condition_17 → uniform_transform_bound_3 → intermediate_field_polynomial_condition_15
theorem analytic_estimate_of_local_bounds (ht : weighted_degree_of_theta_and_valuation_data) (sz : ∀ S, even_theta_relations_valuation_condition S) (inv_product_pos_and_le_inv_mul_pow : theta_valuation_of_admissible_system) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (cls : polynomial_method_condition) (s1 : coordinate_neighborhood true) (s2 : coordinate_neighborhood false)
    (operator_relations_of_anticommutation : graded_family_valuation_of_even_theta_relations) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (first_factor_relation_of_product : polynomial_family_property_1) (cont_diff_at_smul_fderiv_apply : ∀ S, even_theta_root_of_unity_witnesses S) (S : DerivationEmbeddingInvariance) (e : is_admissible_theta_system S) : weighted_degree_sequence_condition S :=
  ht S (sz S) (inv_product_pos_and_le_inv_mul_pow count_le_succ_height_mul_pi exists_integral_tuple_nonvanishing cls s1 s2 S (operator_relations_of_anticommutation count_le_succ_height_mul_pi exists_alg_equiv_of_fixed_values first_factor_relation_of_product S) (cont_diff_at_smul_fderiv_apply S) e)
end finite_scale_index.lie_matrix_subgroup
