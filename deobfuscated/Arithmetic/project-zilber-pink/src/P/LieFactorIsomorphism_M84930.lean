import P.FiniteIndexCondition_M42314
import P.IntegralFieldRealization_M64320

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialPresentation
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialSpan_4
open IntegralExtensionTheory (PeriodGrowthBounds exists_ball_eventually_regular PositiveTraceInvolution weighted_adjoint_sum_eq_basis_sum subfield_analytic_condition HomogeneousConePresentation)
open RationalBoxApproximation (AdicLiftingConditions)

def GaloisRigidEquations (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (w : ℕ) {m : ℕ} (η : complex_coordinate_condition D.n ℝ → Fin m → ℂ) : Prop := AdjointGeneratingTriple.LieStructureConstants D η ∧
  (∀ i, (η · i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ w (η · i)) ∧ ∀ φ ∈ D.affine_pullback_mem, AdicLiftingConditions D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def LieFactorIsomorphism {n r' : ℕ} (L : IntegralLieBracket n) (J : Fin n → ℝ) (Θ : Fin r' → DifferentialGeneratingSystem L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), BoundedFormSystem L J Θ Λ R ξ ∧ ProjectiveImageCriterion L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, ZeroFreePolydisc R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ prime_quotient_substitution_relations L J, ∀ x ∈ con_100 L J Θ {y}, (∀ P ∈ 𝒬, exists_ball_eventually_regular P x = 0 ∨ exists_ball_eventually_regular P x ∈ con_100 L J θ {y}) ∧ ∃ P ∈ 𝒬, exists_ball_eventually_regular P x ≠ 0

def exists_iterate_bounds_and_galois_rigid_equations : Prop := ∀ (D : IsHypersurfacePresentation) M w d, ∀ Γ ≤ D.norm_kronecker_eq_mul M, 3 ∣ M → Γ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, polynomial_differentiation_condition_1.FilteredRationalSection D Γ 1 w (f · i)) → AdjointGeneratingTriple.LieStructureConstants D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.affine_pullback_mem, AdicLiftingConditions D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.norm_kronecker_eq_mul M, β ∉ Γ → f (arithmeticAction_1 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ), ∃ o, IterateGrowthBounds D M w u Γ o ∧ GaloisRigidEquations D Γ w (u · o)
def bounded_affine_lie_morphism_for_even_theta : Prop := derivation_tower_condition fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinear_1 b → D.n + r + j + N + m ≤ b → uniform_size_condition D M b →
  bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ) → IterateGrowthBounds D M (k * j) u Γ o → GaloisRigidEquations D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    ZeroFreePolydisc (A 20 b) Φ ∧ IterateGrowthBounds D M (k * j) u' Γ o' ∧ LocalAutomorphismCompatibility Φ D u' θ j ∧ GaloisRigidEquations D Γ (k * j) (u' · o')
def analytic_on_nhd_chart_component : Prop := derivation_tower_condition fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → IterateGrowthBounds D M (k * j) u Γ o → GaloisRigidEquations D Γ (k * j) (u · o) →
  ∀ c : holds_after_finite_extension.HomogeneousConePresentation D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ weighted_adjoint_sum_eq_basis_sum c.Ω (fun v => u (c.pt v) o) ∧ subfield_analytic_condition c.Ω fun v => u (c.pt v) o
def bounded_witness_of_norm_domination : Prop := derivation_tower_condition fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.norm_kronecker_eq_mul M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  ContainsSpecialLinear_1 R → s + k * j ≤ R → GaloisRigidEquations D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → BoundedFormSystem D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ HomogeneousConePresentation D η θ' Θ 1 l a ∧ PositiveTraceInvolution D.X η (fun y => exists_ball_eventually_regular a (η y)) ∧ bounded_automorphy_condition (A 9 R) (· ∈ PeriodGrowthBounds D.X fun y => exists_ball_eventually_regular a (η y)) ∧
      PositiveTraceInvolution D.X (fun y => mixed_monomial_coordinate 𝒯 1 (θ y) Fin.elim0) Θ
def analytic_descent_condition_2 : Prop := derivation_tower_condition fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, ContainsSpecialLinear_1 b → r + j + m ≤ b → bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ) →
  ZeroFreePolydisc b Φ → IterateGrowthBounds D M (k * j) u Γ o → LocalAutomorphismCompatibility Φ D u θ j → bounded_automorphy_condition (A 9 b) (joint_value_condition D.X (u · o) fun y => mixed_monomial_coordinate 𝒯 1 (θ y) Fin.elim0)
def bounded_automorphy_transfer_1 : Prop := ∀ (D : IsHypersurfacePresentation) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, HomogeneousConePresentation D (κ := κ) (r := r) η θ' Θ k l a →
  ContainsSpecialLinear_1 b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, ZeroFreePolydisc b (a m)) → bounded_automorphy_condition b (joint_value_condition D.X η Z) → bounded_automorphy_condition (A 9 b) (joint_value_condition D.X Θ Z)
def number_field_absolute_value_comparison : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, ContainsSpecialLinear_1 b →
  Fintype.card ι + Fintype.card κ ≤ b → bounded_automorphy_condition b (joint_value_condition X Θ Z) → PositiveTraceInvolution X Z Θ → ∀ x ∈ PeriodGrowthBounds X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, ZeroFreePolydisc (A 20 b) (P i)) ∧
    exists_ball_eventually_regular P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, exists_ball_eventually_regular P (s • Θ y) = t • Z y
def is_regular_within_at : Prop := ∀ b, ContainsSpecialLinear_1 b → ∃ ξ, (∀ z : ℂ, is_dependent_over_set b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : IntegralLieBracket n) J r (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) Γ ζ, BoundedFormSystem L J θ Γ b ζ → BoundedFormSystem L J θ Γ (A 9 b) ξ
def filtration_integrability_condition_1 : Prop := box_parametrization_principle fun L J M s => ∀ Γ, sta_100 L J Γ s → ∀ r (Θ : Fin r → DifferentialGeneratingSystem L J → ℂ) ζ, BoundedFormSystem L J Θ (Γ ⊓ norm_kronecker_eq_mul L J M) s ζ →
  ∃ R < exists_integral_lift_of_integer s, s ≤ R ∧ ContainsSpecialLinear_1 R ∧ LieFactorIsomorphism L J Θ (Γ ⊓ norm_kronecker_eq_mul L J M) M R
def filtration_integrability_of_analytic_extension : Prop := exists_section_separating_translates → analytic_relation_polynomials → independent_multiples_small_span_bound → bounded_forms_realizing_point_cones → exists_iterate_bounds_and_galois_rigid_equations → bounded_affine_lie_morphism_for_even_theta → analytic_on_nhd_chart_component → bounded_witness_of_norm_domination → analytic_descent_condition_2 → bounded_automorphy_transfer_1 → number_field_absolute_value_comparison → is_regular_within_at → ∀ F, EffectiveMatrixTransfer F → AdjointGeneratingTriple.square_corner_polynomial_condition F → filtration_integrability_condition_1
def complex_family_condition : Prop := polynomial_degree_condition_11 → filtration_integrability_condition_1 → FiltrationBreakpoints → finite_index_condition_23

end PolynomialMethods.PolynomialPresentation
