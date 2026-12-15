import P.BoundedWeightedFamilyEstimate_M06019
import P.AdjointRelationOfTraceSqEq_M86076

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)

structure PadicComplexRealization (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) {l : ℕ} (H : WeightedLieBasis D.n l) (P : transform_compatible D.n ℂ) : Prop where
  exi_138 : integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  operator_relations_of_anticommutation : ∀ x, P *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ↔ x ∈ hypersurface_complexity_bound_1 H
  sj : ∀ σ : InvariantTensorStabilizer, SurjectiveLieIntertwiner H H (P⁻¹ * P.map σ)
def local_subgroup_differential_span_certificate : Prop := ∀ D C (g : LocalSubgroupData D C), PadicComplexRealization D g.𝔱 g.H₀ g.P₀
def scale_valuation_restriction_condition : Prop := ∀ D 𝔱 l (H : WeightedLieBasis D.n l) P, Top.is_admissible_form D → PadicComplexRealization D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (block_mem_lie_algebra_iff D.y₀) (S σ (P *ᵥ antilinear_part_eq o)) ≠ 0) ∧ ∃ W, is_lie_invariant D.L W ∧ P *ᵥ antilinear_part_eq o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ antilinear_part_eq o) = c • P *ᵥ antilinear_part_eq o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ antilinear_part_eq o)) z = 0
def prime_matrix_condition_30 : Prop := ∀ D 𝔱 l (H : WeightedLieBasis D.n l) P s op m ν h h_loc_18639, PadicComplexRealization D 𝔱 H P → WeightedAutomorphyData H s op m ν h → H.wt h_loc_18639 ≠ 0 →
  B D.L (block_mem_lie_algebra_iff D.y₀) (P *ᵥ antilinear_part_eq h_loc_18639) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : InvariantTensorStabilizer, (P⁻¹ * P.map σ) a h_loc_18639 ≠ 0) →
  ∃ T, integral_matrix_polynomial_bound.root_coroot_compatibility D.y₀ 𝔱 T ∧ exists_uniform_bound_of_small_sq_integral T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ antilinear_part_eq o ∨ v = P *ᵥ antilinear_part_eq (op o)}
def local_lifts_and_unit_condition : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.valuation_ring_endomorphism w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.valuation_ring_endomorphism ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def prime_matrix_bound_condition : Prop := ∀ (D : IsHypersurfacePresentation) p (v : integral_matrix_polynomial_bound.PadicComplexValuation p) (g g' : transform_compatible D.n ℂ), ∀ y ∈ D.X, p.Prime → L.SurjectiveParabolicLieEndomorphism D.L g → g * g' = 1 → (∀ σ : InvariantTensorStabilizer, g.map σ = g) →
  g *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, intermediate_field_of_polynomial_hypotheses θ = g ∧ int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ y = y
def polynomial_coefficient_condition_5 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => (∃ P P' : transform_compatible D.n e.W, bounded_weighted_family_estimate e P = e.P₀ ∧ bounded_weighted_family_estimate e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : complex_coordinate_condition D.n e.W) (k : ℕ),
  (∀ (σ : InvariantTensorStabilizer) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.valuation_ring_endomorphism (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : complex_coordinate_condition D.n ℚ) (x' : complex_coordinate_condition D.n e.W), block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.valuation_ring_endomorphism (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def matrix_descent_1 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.valuation_ring_endomorphism z = z → ∃ (θ : transform_compatible D.n ℚ) (u : Fin e.l₀ → e.Wˣ), int_102 D p θ ∧
  trdeg_of_independent_coordinate_polynomials θ D.y₀ = D.y₀ ∧ intermediate_field_of_polynomial_hypotheses θ * e.P₀ = e.P₀ * bounded_weighted_family_estimate e (exists_uniform_fixed_space_bounds e.H₀ u) ∧ (∀ k, e.valuation_ring_endomorphism (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (exi_103 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : InvariantTensorStabilizer) V, matrix_pair_compatible_1 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → exi_103 u w = 1)
def prime_matrix_condition_9 : Prop := automorphic_norm_condition_1 → local_subgroup_differential_span_certificate → matrix_descent_1 → valuation_transform_hypothesis

end finite_scale_index.period_coordinate_list.MatrixModules
