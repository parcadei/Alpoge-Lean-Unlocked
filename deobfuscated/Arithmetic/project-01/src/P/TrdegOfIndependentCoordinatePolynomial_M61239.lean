import P.ExistsUniformAdjointResidualBound_M47487

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

variable {n : ℕ}

abbrev AnalyticLocalSection (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section AffineRatioCover
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def trdeg_of_independent_coordinate_polynomials (c c' : AnalyticLocalSection n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : AnalyticLocalSection n M) (y : E n) : E n →L[ℝ] E n := trdeg_of_independent_coordinate_polynomials c (chartAt (E n) (c.symm y)) y
def section_linearization (c : AnalyticLocalSection n M) (y : E n) : E n →L[ℝ] E n := trdeg_of_independent_coordinate_polynomials (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def is_regular_section (c : AnalyticLocalSection n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (trdeg_of_independent_coordinate_polynomials c (chartAt (E n) x₀) (c x)).det
def differentiable_chart_transitions (c : AnalyticLocalSection n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def local_section_transform_3 (g : M → transform_compatible n) (c : AnalyticLocalSection n M) (y : E n) : transform_compatible n := pull (toP c y) (g (c.symm y))
def local_section_map (w : M → E n) (c : AnalyticLocalSection n M) (y : E n) : E n := section_linearization c y (w (c.symm y))
def local_linear_field (μ : M → E n →L[ℝ] E n) (c : AnalyticLocalSection n M) (y : E n) : E n →L[ℝ] E n := section_linearization c y ∘L μ (c.symm y) ∘L toP c y
def local_section_differential_1 (η : M → E n →L[ℝ] ℂ) (c : AnalyticLocalSection n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def local_section_value_1 (Ω : M → ℂ) (c : AnalyticLocalSection n M) (y : E n) : ℂ := (exists_section_derivative_matrix (toP c y)).det * Ω (c.symm y)

def locally_smooth_in_sections {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : AnalyticLocalSection n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, differentiable_chart_transitions c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def local_matrix_coordinate_condition (g : E n → transform_compatible n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, exists_simple_lie_algebra_realization k (fun z => θ z j) y = g y j k ∧ dependent_pair_germ_bound k (fun z => θ z j) y = dependent_pair_germ_bound j (fun z => θ z k) y

def NonvanishingThetaIndex (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : AnalyticLocalSection n M, differentiable_chart_transitions c ∧ x ∈ c.source ∧ analytic_at_point (local_section_value_1 Ω c) (c x)

def ResidueBasisLifts (μ : M → E n →L[ℝ] E n) (c : AnalyticLocalSection n M) (W : E n → E n) (x : M) : Prop := differentiable_chart_transitions c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ dist_le_of_approximates_linear (local_linear_field μ c y) = dist_le_of_approximates_linear (fderiv ℝ W y)

def continuous_linear_family_condition_1 (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, ResidueBasisLifts μ c W x
def continuous_linear_family_condition (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, ResidueBasisLifts μ c (local_section_map w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

def ExteriorOperatorData.rep (u : M → V) (c : AnalyticLocalSection n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def ExteriorOperatorData.section_operator_1 (a : M → V →L[ℂ] V) (c : AnalyticLocalSection n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (section_linearization c y)
def ExteriorOperatorData.matrix_directional_derivative (u : M → V) (x : M) : V := G.deriv_adjoint_exponential (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def ExteriorOperatorData.ext (c : AnalyticLocalSection n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (section_linearization c (c x)) (f (c x))

end AffineRatioCover

structure CompactChartedSpace (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [exists_finite_valuation_cover_2 : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  integral_of_derivation_valuation_bounds : ∀ x : M, differentiable_chart_transitions (chartAt (E n) x)
  g : M → transform_compatible n
  pos : ∀ x, (g x).PosDef
  wedge_derivative_formula : ∀ x : M, ∃ c θ, differentiable_chart_transitions c ∧ x ∈ c.source ∧ local_matrix_coordinate_condition (local_section_transform_3 g c) θ (c x)

attribute [instance] CompactChartedSpace.top CompactChartedSpace.t2 CompactChartedSpace.exists_finite_valuation_cover_2 CompactChartedSpace.ch
instance (Z : CompactChartedSpace n) : MeasurableSpace Z.M := borel Z.M
instance (Z : CompactChartedSpace n) : BorelSpace Z.M := ⟨rfl⟩

def CompactChartedSpace.chart_measure_condition (Z : CompactChartedSpace n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : AnalyticLocalSection n Z.M, is_regular_section c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure ProjectiveImageCriterion (G : ExteriorOperatorData n V) (Z : CompactChartedSpace n) where
  μ : Measure Z.M
  compact_chart_density_gluing : Z.chart_measure_condition μ
  S : Type
  [grp : NormedAddCommGroup S]
  [split_frame_polynomial_bound : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ locally_smooth_in_sections (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.matrix_directional_derivative (ι s)

attribute [instance] ProjectiveImageCriterion.grp ProjectiveImageCriterion.split_frame_polynomial_bound

namespace ProjectiveImageCriterion
variable {G : ExteriorOperatorData n V} {Z Z₀ : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z)

def ContinuousAutomorphismLift (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def frobenius_descent_of_stable (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.ContinuousAutomorphismLift X a then h.choose else 0
open Classical in
def gram_form_eq_quadratic_of_sum (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : ComplexOperatorData K.S := ⟨n, K.d, K.frobenius_descent_of_stable fun _ => G.N, K.frobenius_descent_of_stable fun x => G.L (Z.g x), K.frobenius_descent_of_stable fun x => G.Λ (Z.g x), K.frobenius_descent_of_stable fun _ => G.h⟩
def translated_coordinate_estimate (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.frobenius_descent_of_stable fun x => G.translated_coordinate_estimate (μ x)
def section_operator (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.frobenius_descent_of_stable fun x => G.section_operator (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.gram_form_eq_quadratic_of_sum fun x => Ω x • G.top
def exi_111 : ℕ := Module.finrank ℂ K.P.completion_submodule
end ProjectiveImageCriterion

def adjoin_generator_comparison {Z₀ Z : CompactChartedSpace n} (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) : AnalyticLocalSection n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def chart_homeomorphism_compatible {Z₀ Z : CompactChartedSpace n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, is_regular_section (adjoin_generator_comparison Φ (chartAt (E n) z))
def chart_homeomorphism_compatibility {Z₀ Z : CompactChartedSpace n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, differentiable_chart_transitions (adjoin_generator_comparison Φ (chartAt (E n) z))

def projective_pullback_compatible {G : ExteriorOperatorData n V} {Z₀ Z : CompactChartedSpace n} (K₀ : ProjectiveImageCriterion G Z₀) (K : ProjectiveImageCriterion G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, is_regular_section c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (adjoin_generator_comparison Φ c) y = G.rep (K.ι s) c y

def chart_compatible {Z₀ Z : CompactChartedSpace n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : AnalyticLocalSection n Z₀.M)
  (c : AnalyticLocalSection n Z.M) (measure_parameter θ : E n → Fin n → ℂ) (ψ : E n → ℂ), differentiable_chart_transitions c₀ ∧ differentiable_chart_transitions c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    local_matrix_coordinate_condition (local_section_transform_3 Z₀.g c₀) measure_parameter (c₀ x) ∧ local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      local_section_differential_1 η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (derivation_eq_on_transcendence_basis j ∘L trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) y) - ∑ j, measure_parameter y j • derivation_eq_on_transcendence_basis j + fderiv ℝ ψ y

section EquivariantHeightBounds
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure ChartedDeformationData (O : Set B) (Z : B → CompactChartedSpace n) (Z₀ : CompactChartedSpace n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : AnalyticLocalSection n Z₀.M)
    (c : ∀ t : O, AnalyticLocalSection n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  differential_at_center : differentiable_chart_transitions c₀
  integral_of_derivation_valuation_bounds : ∀ t, differentiable_chart_transitions (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → transform_compatible n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → local_section_transform_3 (Z t).g (c t) (φ (y, t)) = γ (y, t)
  has_deriv_at_matrix_subst : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, dist_le_of_approximates_linear X = dist_le_of_approximates_linear (local_linear_field (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → local_section_value_1 (Ω t) (c t) (φ (y, t)) = F (y, t)

structure ChartwiseTriviality (O : Set B) (Z : B → CompactChartedSpace n) (Z₀ : CompactChartedSpace n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, ChartedDeformationData O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, chart_compatible (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, NonvanishingThetaIndex (n := n) (Ω t)

end EquivariantHeightBounds

def compact_chart_comparison (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ExteriorOperatorData n V) (Z : CompactChartedSpace n) (_K : ProjectiveImageCriterion G Z), Prop) : Prop :=
  exterior_operator_principle fun n V _ _ _ G => ∀ (Z : CompactChartedSpace n) (K : ProjectiveImageCriterion G Z), p n V G Z K

def projective_image_lifted_basis_condition : Prop := exterior_operator_principle fun n _ _ _ _ G => ∀ Z : CompactChartedSpace n, Nonempty (ProjectiveImageCriterion G Z) ∧
  ∀ K : ProjectiveImageCriterion G Z, K.P.commuting_lefschetz_and_bounded_operators ∧ ∃ b : Fin K.exi_111 → Completion K.S, K.P.IntegralDifferentialBasis b

def differential_continuity_hypothesis : Prop := compact_chart_comparison fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IntegralDifferentialBasis b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, continuous_linear_family_condition_1 μ → continuous_linear_family_condition_1 μ' →
    (∀ a : ℂ, continuous_linear_family_condition_1 (a • μ + μ') ∧ K.translated_coordinate_estimate (a • μ + μ') = a • K.translated_coordinate_estimate μ + K.translated_coordinate_estimate μ') ∧
    (continuous_linear_family_condition (μ - μ') → completion_tuple b (K.translated_coordinate_estimate μ) = completion_tuple b (K.translated_coordinate_estimate μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, transformation_factor (Z.g x) (dist_le_of_approximates_linear (μ x) w) ≤ c ^ 2 * transformation_factor (Z.g x) w) → ‖exi_110 (completion_tuple b (K.translated_coordinate_estimate μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def differentiability_condition_33 : Prop := compact_chart_comparison fun n _ _ _ _ G Z K => ∀ (Z₀ : CompactChartedSpace n) (K₀ : ProjectiveImageCriterion G Z₀) (Φ : Z₀.M ≃ₜ Z.M), chart_homeomorphism_compatibility Φ →
  chart_compatible Φ → K.exi_111 = K₀.exi_111 ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.IntegralDifferentialBasis b →
    K₀.P.IntegralDifferentialBasis b₀ → ∀ μ μ₀, (∀ x, ∃ c W, ResidueBasisLifts μ c W (Φ x) ∧ ResidueBasisLifts μ₀ (adjoin_generator_comparison Φ c) W x) →
      ‖exi_110 (completion_tuple b (K.translated_coordinate_estimate μ))‖ = ‖exi_110 (completion_tuple b₀ (K₀.translated_coordinate_estimate μ₀))‖

def continuous_differential_condition_1 : Prop := compact_chart_comparison fun n _ _ _ _ G Z₀ K₀ => finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n)
  (K : ∀ t, ProjectiveImageCriterion G (Z t)) Φ μ 𝓢, ChartwiseTriviality O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).exi_111 = K₀.exi_111 ∧ ∀ v, continuous_linear_family_condition_1 (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.IntegralDifferentialBasis (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = completion_tuple (b t) ((K t).translated_coordinate_estimate (μ t v))) ∧
        CommutingNilpotentFamily n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def differential_continuity_condition_11 : Prop := compact_chart_comparison fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IntegralDifferentialBasis b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), NonvanishingThetaIndex (n := n) Ω → (∀ x, Ω x ≠ 0) → completion_tuple b (K.translated_coordinate_estimate μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ResidueBasisLifts μ c W x ∧ local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, exists_simple_lie_algebra_realization k φ y = ∑ j, W y j * local_section_transform_3 Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, differentiable_chart_transitions c → x ∈ c.source → ResidueBasisLifts μ c (local_section_map w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, exists_simple_lie_algebra_realization k (f ∘ c.symm) (c x) = ∑ j, local_section_map w c (c x) j * local_section_transform_3 Z.g c (c x) j k

def top_form_eigenvalue_and_norm_identity : Prop := compact_chart_comparison fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, NonvanishingThetaIndex (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.disjoint_average_norm_dist_bounds (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end ProjectiveVarieties_1.centralizes_rational_vector
