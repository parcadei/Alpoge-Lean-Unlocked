import P.ImaginaryUnitSmulTwice_M98841
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def norm_kernel_descent (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℝ) : ℝ := x ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ x

def analytic_derivative_condition_13 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) matrix_point_compatibility →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def symmetric_comparison_on_ball : Prop := ∀ (g : ℕ) (a : HasComplexityBound g), a.projective_chart_valuation_estimate → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def analytic_derivative_condition_4 : Prop := holds_for_admissible_forms.complex_sequence_estimate → holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → analytic_derivative_condition_13 → symmetric_comparison_on_ball
def analytic_differential_hypothesis_2 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ exi_130 g, (∀ (γ : GermExpressionBound g) x, norm_kernel_descent (arithmeticAction_1 γ.1 τ) (integral_matrix_over_ring ℝ γ *ᵥ x) = norm_kernel_descent τ x) ∧
  (∀ B, 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ exi_130 g,
    (∀ (B μ : ℝ) (A : upper_half_plane_relation g ℝ), 0 ≤ μ → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data B (complex_of_rooted_direction_system τ') → (∀ x, norm_kernel_descent τ' (A *ᵥ x) ≤ μ ^ 2 * norm_kernel_descent τ x) →
      has_normalized_inverse_data (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : GermExpressionBound g, Eqv κ (arithmeticAction_1 γ.1 τ) (arithmeticAction_1 γ.1 τ')) ∧
      (∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (κ * B) (complex_of_rooted_direction_system τ')) ∧
      ∀ (B : ℝ) (γ : GermExpressionBound g), τ' = arithmeticAction_1 γ.1 τ → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * B * κ) γ.1 ∧ has_normalized_inverse_data (C * B * κ) (γ⁻¹).1
def paired_representation_differential_bound : Prop := coefficientNorm_1 → nondegenerate_matrix_conditions → analytic_differential_hypothesis_2
def sym_pair_equiv_of_weight_compatibility : Prop := ∀ (g : ℕ) (β : ℂ → invariant_forms_submodule g), AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility (weight_submonoid g) → ∀ u₀ ∈ matrix_point_compatibility, ∀ u ∈ matrix_point_compatibility,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def sym_pair_equiv_of_differential_hypotheses : Prop := symmetric_comparison_on_ball → analytic_differential_hypothesis_2 → sym_pair_equiv_of_weight_compatibility
def analytic_matrix_condition_17 : Prop := ∀ (g k : ℕ) (a : HasComplexityBound g), a.projective_chart_valuation_estimate → (∀ b, ArithmeticHypotheses SplitLieQuotient k a b → b.projective_chart_valuation_estimate ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : invariant_forms_submodule g → invariant_forms_submodule g'), AnalyticOnNhd ℂ f (weight_submonoid g) → Set.MapsTo f (weight_submonoid g) (weight_submonoid g') →
      (a.map f).projective_chart_valuation_estimate ∧ ArithmeticHypotheses SplitLieQuotient k (a.map f) (b.map f)) ∧
  (∀ b : HasComplexityBound g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → SplitLieQuotient a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* GermExpressionBound g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (ρ δ)))) → GeneratedSublattice A m γ → ArithmeticHypotheses SplitLieQuotient (m * (k + 1) + 1) a (a.map (act_on_analytic_coordinates (ρ γ)))
def analytic_matrix_of_differential_hypotheses : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → com_125 → symmetric_comparison_on_ball → analytic_differential_hypothesis_2 → analytic_matrix_condition_17
def parabolic_automorphism_condition_1 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), Isr_100 4 (T - 1) →
  (∀ n : ℕ, has_normalized_inverse_data (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def analytic_derivative_condition_10 : Prop := ∀ (g m : ℕ) (β : ℂ → invariant_forms_submodule g), AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility (weight_submonoid g) → 0 < m →
  (∀ u ∈ matrix_point_compatibility, β (u + m) = β u) → ∃ b, TwoPointTestFunction β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def analytic_differential_relation_3 : Prop := symmetric_comparison_on_ball → analytic_differential_hypothesis_2 → analytic_derivative_condition_10
def analytic_derivative_hypothesis_2 : Prop := ∀ (g m : ℕ) (β : ℂ → invariant_forms_submodule g) (T : GermExpressionBound g), AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility (weight_submonoid g) → 0 < m →
  congruent_at_prime 4 T.1 1 → (∀ u ∈ matrix_point_compatibility, β (u + m) = act_on_analytic_coordinates T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ PlaceSpecialization (T.1 - 1) ∧
    (T = 1 → ∃ b, TwoPointTestFunction β b) ∧ (plane_map_condition β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (arithmeticAction_1 T.1 (sym (β I))) ∧
    ∀ b, TwoPointTestFunction β b → Eqv (4 * m) (sym (β I)) (sym b)
def paired_representation_derivative_condition : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → analytic_differential_hypothesis_2 → sym_pair_equiv_of_weight_compatibility → parabolic_automorphism_condition_1 → analytic_derivative_condition_10 → analytic_derivative_hypothesis_2
def minor_function_space : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (conjugate_point_condition g (Option d) e)) (Γ : Subgroup (GermExpressionBound g)) (X r : ℝ) (y : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → bounded_orbit_condition X S Γ →
  (∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) h ≠ 0) → (∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings r y u, q) ∈ S → ∃ β, PolynomialIdentityWitness S r y β ∧ β u = q) ∧
    ∀ β, PolynomialIdentityWitness S r y β → (∀ β', PolynomialIdentityWitness S r y β' → ∀ γ ∈ Γ, β' I = exists_rational_matrix_polynomials γ (β I) → ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials T (β u)
def minor_function_space_of_analytic_hypotheses : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → holds_for_admissible_forms.analytic_extension_condition_41 → analytic_continuity_condition_5 → minor_function_space
def local_fiber_equivalence_mod_three : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)) (b : d → ℂ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def local_analytic_condition_1 : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → symmetric_comparison_on_ball → analytic_differential_hypothesis_2 → local_fiber_equivalence_mod_three
def integer_polynomial_root_and_separation_bounds : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def analytic_map_differential_bound : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), Pol_100 X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (complexify_polynomial_1 h)
def analytic_extension_condition_3 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Pol_100 X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (complexify_polynomial_1 h) ≠ 0
def analytic_differentiability_condition_3 : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def analytic_derivative_condition_6 : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Pol_100 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := difference_eq_sum_self_pairings r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) (complexify_polynomial_1 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → hol_101 (complexify_polynomial_1 h) b o') ∧ eval o D ≠ 0 ∧ (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).Finite ∧
    (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).Nonempty ∧ ((homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).ncard : ℝ) ≤ X ∧ complex_set_radius_condition (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → complex_coordinate_bound (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def analytic_regularity_condition_3 : Prop := eliminant_differential_continuity_condition → integer_polynomial_root_and_separation_bounds → analytic_map_differential_bound → analytic_extension_condition_3 → analytic_derivative_condition_6

def period_block_hom_condition : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (g + g) R, (∀ a, φ a = combine_period_blocks a) ∧
    (∀ a : Bool → upper_half_plane_relation g R, (combine_period_blocks a)ᵀ = combine_period_blocks fun j => (a j)ᵀ) ∧ combine_period_blocks (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → upper_half_plane_relation g R) i j p q, combine_period_blocks a (Sum.map (exists_map_of_aeval_eq_zero_iff i) (exists_map_of_aeval_eq_zero_iff i) p) (Sum.map (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : coordinate_linear_map_2 (g + g), ∃ j p, x = Sum.map (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j) p) ∧
  ∃ φ : (Bool → GermExpressionBound g) →* GermExpressionBound (g + g), ∀ γ, (φ γ).1 = combine_period_blocks fun j => (γ j).1
def analytic_differential_principle : Prop := ∀ g, (∀ j, ∃ π : invariant_forms_submodule (g + g) →L[ℂ] invariant_forms_submodule g, ∀ v, π v = invariant_form_block j v) ∧
  (∃ ι : (Bool → invariant_forms_submodule g) →L[ℂ] invariant_forms_submodule (g + g), ∀ v, ι v = pair_invariant_forms v) ∧ (∀ j, Set.MapsTo (invariant_form_block j) (weight_submonoid (g + g)) (weight_submonoid g)) ∧
  ∀ v : Bool → invariant_forms_submodule g, (∀ j, invariant_form_block j (pair_invariant_forms v) = v j) ∧ ((∀ j, v j ∈ weight_submonoid g) → pair_invariant_forms v ∈ weight_submonoid (g + g) ∧
    lift_paired_indices (pair_invariant_forms v) = combine_period_blocks (fun j => lift_paired_indices (v j)) ∧
    (∀ (γ : GermExpressionBound (g + g)) (δ : Bool → GermExpressionBound g), γ.1 = combine_period_blocks (fun j => (δ j).1) →
      act_on_analytic_coordinates γ (pair_invariant_forms v) = pair_invariant_forms fun j => act_on_analytic_coordinates (δ j) (v j)) ∧
    ∀ κ (v' : Bool → invariant_forms_submodule g), (∀ j, v' j ∈ weight_submonoid g) → Eqv κ (sym (pair_invariant_forms v)) (sym (pair_invariant_forms v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def analytic_differential_principle_of_bounds : Prop := coefficientNorm_1 → holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → period_block_hom_condition → analytic_differential_principle
def paired_principal_open_realization : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (conjugate_point_condition g d e))
  (Γ : Bool → Subgroup (GermExpressionBound g)), (∀ j, InvariantPrincipalOpenData h (S j) (Γ j) ∧ conjugate_set_condition_1 (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (GermExpressionBound (g + g))) (ρ : Bool → Γ' →* GermExpressionBound g),
    InvariantPrincipalOpenData h {p | ∃ v, p.2.1 = pair_invariant_forms v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = combine_period_blocks fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → GermExpressionBound g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def analytic_differential_bound : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → period_block_hom_condition → analytic_differential_principle → paired_principal_open_realization
def analytic_differentiation_principle : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → IsFractionFieldImage K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def kronecker_sum_representation_condition : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : holds_for_admissible_forms.PolynomialMatrixRepresentation g p), ∃ R' : holds_for_admissible_forms.PolynomialMatrixRepresentation g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.mal_100 a = kroneckerMap (· * ·) (R.mal_100 a) 1 + kroneckerMap (· * ·) 1 (R.mal_100 a)
def analytic_extension_condition_6 : Prop := holds_for_admissible_forms.dedekind_valuation_condition_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → kronecker_sum_representation_condition
def derivative_estimate : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → IsConnected S → ∀ Λ : Set (HomogeneousDerivationPolynomial g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, germ_derivation_polynomial γ * y * germ_derivation_polynomial γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (DomainScaleBound (lift_paired_indices p.2.1 - lift_paired_indices q.2.1) (lift_paired_indices p.2.1 - lift_paired_indices q.2.1)) Λ
def derivative_estimate_of_analytic_regularity_1 : Prop := holds_for_admissible_forms.analytic_regularity_hypothesis → kronecker_sum_representation_condition → holds_for_admissible_forms.intermediate_field_analyticity_2 → derivative_estimate
def tagged_matrix_inverse_separation_condition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d e))
  (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → IsConnected S → ∃ Z : upper_half_plane_relation g ℝ, (∀ γ ∈ Γ, period_relation_action ℝ γ Z = Z) ∧
    ∀ p ∈ S, holds_for_admissible_forms.is_automorphic_at Γ (lift_paired_indices p.2.1 - Z)
def analytic_variation_condition : Prop := holds_for_admissible_forms.continuous_derivative_bound_3 → holds_for_admissible_forms.lattice_pair_integral_polynomial_condition → holds_for_admissible_forms.germ_subgroup_scalar_extension → lie_trace_nondegeneracy → tagged_matrix_inverse_separation_condition
def exists_prime_support_log_norm_le {d e : Type} (S : Set (conjugate_point_condition (g + g) d e)) : Set (Bool → WittCoordinateLift g) := (fun p j => sym (invariant_form_block j p.2.1)) '' S
def even_theta_parameter_criterion : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + g) d e))
  (Γ : Subgroup (GermExpressionBound (g + g))) (ρ : Bool → Γ →* GermExpressionBound g), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → IsConnected S → FilteredNilpotentGenerators S Γ ρ →
  (∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1) → Inv_100 ρ (exists_prime_support_log_norm_le S)
def even_theta_of_differential_hypotheses : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → period_block_hom_condition → analytic_differential_principle → derivative_estimate → tagged_matrix_inverse_separation_condition → even_theta_parameter_criterion

structure PairedRepresentationBounds {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* GermExpressionBound g) (𝒯 : Set (Bool → WittCoordinateLift g)) (A : Set G) (a : HasComplexityBound g)
    (τ₀ : Bool → WittCoordinateLift g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  pro_100 : Inv_100 ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (arithmeticAction_1 (ρ j γ).1 (τ₀ j))
  pairing_bound_of_geometric_decay : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), root_coordinate_condition 𝔥 (τ false) ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def analytic_regular_condition : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (g + g) (Option d) e)) (Γ : Subgroup (GermExpressionBound (g + g)))
  (ρ : Bool → Γ →* GermExpressionBound g), 2 ≤ X → Pol_100 X h → MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → conjugate_set_condition_1 S → IsConnected S →
  FilteredNilpotentGenerators S Γ ρ → (∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1) → bounded_orbit_condition X S Γ → conjugate_point_bound c₀ X S →
  ∃ r y n β eve_101 T A a τ₀, PairedOrbitFiltration (complexify_polynomial_1 h) S Γ ρ X r y n β eve_101 T ∧ PairedRepresentationBounds c₀ ρ (exists_prime_support_log_norm_le S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : GermExpressionBound g, has_normalized_inverse_data (Real.exp (X ^ c)) (complex_of_rooted_direction_system (arithmeticAction_1 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticAction_1 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, TwoPointTestFunction (fun u => invariant_form_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def analytic_differentiability_condition_1 : Prop := holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → holds_for_admissible_forms.differential_extension_condition_2 → com_125 → linear_map_analytic_condition → uniform_orbit_representative_condition → analytic_differential_hypothesis_2 → analytic_matrix_condition_17 → analytic_derivative_hypothesis_2 → minor_function_space → local_fiber_equivalence_mod_three → analytic_differentiability_condition_3 → analytic_derivative_condition_6 →
  analytic_differential_principle → even_theta_parameter_criterion → analytic_regular_condition
end SiegelGeometry.weighted_degree_sequence_condition
