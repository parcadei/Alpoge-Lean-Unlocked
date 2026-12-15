import P.ExistsBoundedRationalWitness_M26497
import P.PowerSeriesEvaluationCondition_M24435
import P.RationalAdjointSpan_M57200

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial Filter Topology Metric
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)

def PeriodGrowthBounds {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def exists_ball_eventually_regular {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def PositiveTraceInvolution (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def linear_transform_condition (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure Num_100 {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : exists_ball_eventually_regular a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, HomogeneousEliminationData (exists_ball_eventually_regular a x) (exists_ball_eventually_regular a x') → HomogeneousEliminationData x x'
  scalar_eq_zero_of_tangent_relation : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def weighted_adjoint_sum_eq_basis_sum : Prop := ∀ v ∈ Ω, ∀ q₀, HomogeneousEliminationData (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ PeriodGrowthBounds Ω p → HomogeneousEliminationData (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), HomogeneousEliminationData (p z.1) z.2 → Ψ z.2 = z.1
def subfield_analytic_condition : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, HomogeneousEliminationData (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ HomogeneousEliminationData (p w) (p (g w))
def analytic_field_condition_15 : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ PeriodGrowthBounds Ω p) → ∀ v ∈ Ω,
  HomogeneousEliminationData (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ HomogeneousEliminationData (p (y t)) (u t)
end
def uniform_hypersurface_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (complex_coordinate_condition D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  indexed_box_principle fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    PositiveTraceInvolution D.X θ (fun y => exists_ball_eventually_regular a₀ (θ y)) → P D M κ μ θ k a₀

def theta_chart_analyticity_condition : Prop := indexed_box_principle fun D _ _ _ θ => ∀ c : holds_after_finite_extension.HomogeneousConePresentation D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ weighted_adjoint_sum_eq_basis_sum c.Ω (fun v => θ (c.pt v)) ∧
  subfield_analytic_condition c.Ω fun v => θ (c.pt v)
def analytic_intermediate_field_condition_3 : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → weighted_adjoint_sum_eq_basis_sum Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  PositiveTraceInvolution Ω θ (fun v => exists_ball_eventually_regular a₀ (θ v)) → Num_100 (PeriodGrowthBounds Ω θ) (PeriodGrowthBounds Ω fun v => exists_ball_eventually_regular a₀ (θ v)) k a₀ ∧
    ∀ a, Num_100 (PeriodGrowthBounds Ω θ) (PeriodGrowthBounds Ω fun v => exists_ball_eventually_regular a₀ (θ v)) k a → weighted_adjoint_sum_eq_basis_sum Ω fun v => exists_ball_eventually_regular a (θ v)
def local_valuation_hypothesis_2 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → weighted_adjoint_sum_eq_basis_sum Ω p → subfield_analytic_condition Ω p → analytic_field_condition_15 Ω p
def polynomial_descent_of_iterate : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → analytic_field_condition_15 Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ PeriodGrowthBounds Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def polynomial_atlas_prime_condition : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), bounded_automorphy_condition R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def analytic_differential_criterion : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → bounded_automorphy_condition R S →
  P.totalDegree ≤ R → (∀ x, S x → dependent_automorphy_entries ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def number_field_absolute_value_condition_17 : Prop := uniform_hypersurface_condition fun D _ κ μ _ _ θ k a₀ => ∀ R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  bounded_automorphy_condition R (· ∈ PeriodGrowthBounds D.X θ) → bounded_automorphy_condition R (· ∈ PeriodGrowthBounds D.X fun y => exists_ball_eventually_regular a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ ZeroFreePolydisc (A 90 R) (a m)) ∧ ∀ y ∈ D.X, HomogeneousEliminationData (exists_ball_eventually_regular a₀ (θ y)) (exists_ball_eventually_regular a (θ y))
structure HomogeneousConePresentation (D : IsHypersurfacePresentation) {κ : Type} {r : ℕ} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (Θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, con_100 D.L D.y₀ θ' {y} = PeriodGrowthBounds {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, HomogeneousEliminationData (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (exists_ball_eventually_regular a (θ y))
  inv : PositiveTraceInvolution D.X θ Θ
def integral_form_condition : Prop := ∀ (D : IsHypersurfacePresentation) M k₀ n (θ : complex_coordinate_condition D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → analytic_matrix_data.AnalyticParametrization M k₀ θ → ContainsSpecialLinear_1 R → k₀ ≤ R →
  ProjectiveImageCriterion D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ HomogeneousConePresentation D θ θ' Θ k (k₀ - 1) a ∧ PositiveTraceInvolution D.X θ (fun y => exists_ball_eventually_regular a (θ y)) ∧
    bounded_automorphy_condition (A 9 R) (· ∈ PeriodGrowthBounds D.X fun y => exists_ball_eventually_regular a (θ y))
def intermediate_valuation_condition_3 : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → linear_transform_condition θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K (exists_ring_maps_with_nilpotent_images 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (exists_ball_eventually_regular (g j) (θ y)) P = 0
def continuous_differential_condition_4 : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] r θ θ' Θ k l a, HomogeneousConePresentation D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) Y → linear_transform_condition Θ Set.univ w ω Y → ∃ ω', linear_transform_condition θ Set.univ w ω' Y
def analytic_hypersurface_estimate (D : IsHypersurfacePresentation) (M : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.norm_kronecker_eq_mul M ≤ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 → ∀ V, Closed_1 D.L D.y₀ Γ V → (∃ δ, is_relative_polynomial_zero_locus D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → complex_intermediate_field_bound d K → ζ ∈ K → is_relative_polynomial_zero_locus D.X θ K δ V →
    {W | domain_pair_condition D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | domain_pair_condition D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, domain_pair_condition D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ linear_transform_condition θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) Y → ∃ ω', linear_transform_condition θ Set.univ w ω' Y) → ValuationExtensionWithFrame D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ subgroup_growth_condition_1 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def algebraic_parameter_theta_condition : Prop := indexed_box_principle fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → SiegelGeometry.F.Spec D.X θ (F.field_matrix_data D M) (F.coordinate_neighborhood_1 D M) (F.coordinate_set_bound_2 D M) ζ →
  F.ModularDivisibilityData D M θ b C → F.arithmetic_analytic_bound_1 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    analytic_hypersurface_estimate D M θ ζ (fun δ e => (exists_ring_maps_with_nilpotent_images 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def polynomial_method_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' infinite_place_bounds_1, HomogeneousConePresentation D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → is_dependent_over_set b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  analytic_hypersurface_estimate D M θ ζ C infinite_place_bounds_1 → (∀ δ e, exists_ring_maps_with_nilpotent_images 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → derivation_scalar_integrality D.L D.y₀ θ' M ζ' C' infinite_place_bounds_1
def analytic_field_condition_5 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ J' ∈ prime_quotient_substitution_relations L J, ∀ M R r (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) ζ, ProjectiveImageCriterion L J θ M R ζ →
  ∃ θ' : Fin r → DifferentialGeneratingSystem L J' → ℂ, ProjectiveImageCriterion L J' θ' M R ζ ∧ ∀ c k, derivation_scalar_integrality L J' θ' M ζ c k → derivation_scalar_integrality L J θ M ζ c k
def polynomial_filtration_condition_2 : Prop := F.field_matrix_condition → K.power_series_valuation_hypothesis → K.number_field_valuation_condition_21 → algebraic_parameter_theta_condition → analytic_field_condition_5 → integral_form_condition → number_field_absolute_value_condition_17 → polynomial_method_condition_1 → ∀ F, EffectiveMatrixTransfer F → RelativeForm_1

end PolynomialMethods.IntegralExtensionTheory
