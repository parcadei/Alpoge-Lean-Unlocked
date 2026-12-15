import P.IsIntegralOfPrimeLocalTests_M62199

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

variable {n : ℕ} {Z X : CompactChartedSpace n}

def exists_column_choice_for_det_product (ψ : Z.M → X.M) (c : AnalyticLocalSection n Z.M) (c' : AnalyticLocalSection n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def map_prod_det (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (exists_column_choice_for_det_product ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : AnalyticLocalSection n Z.M) (c' : AnalyticLocalSection n X.M) (z : Z.M) : Prop :=
  differentiable_chart_transitions c ∧ differentiable_chart_transitions c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def DifferentialPointConfiguration (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ analytic_at_point (exists_column_choice_for_det_product ψ c c') (c z) ∧
  analytic_at_point (fun y => (exists_section_derivative_matrix (toP c' (exists_column_choice_for_det_product ψ c c' y))).det * F (c.symm y)) (c z)

def ideal_pair_compatibility (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := continuous_linear_family_condition_1 ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', ResidueBasisLifts μ c W z ∧ ResidueBasisLifts ν c' W' (ψ z) ∧
    analytic_at_point (fun y => section_linearization c' (exists_column_choice_for_det_product ψ c c' y) (w (c.symm y)) - fderiv ℝ (exists_column_choice_for_det_product ψ c c') y (W y) + W' (exists_column_choice_for_det_product ψ c c' y)) (c z)

def ExteriorOperatorData.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (map_prod_det ψ z) (a z G.top)

def ExteriorOperatorData.exterior_operator_local_estimate {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.translated_coordinate_estimate (ν x)).prod

def exterior_operator_transformation_law : Prop := exterior_operator_principle fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : transform_compatible n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → is_admissible_operator A → (∀ w, transformation_factor g' (A w) ≤ transformation_factor g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), analytic_at_point τ y → analytic_at_point φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.extend_finsupp_equiv u (τ y) = 0 → G.extend_finsupp_equiv (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → analytic_at_point (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (w z) (u (τ z)))) y ∧
        G.extend_finsupp_equiv (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (w z) (u (τ z)))) y =
          G.translated_coordinate_estimate (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.translated_coordinate_estimate (fderiv ℝ W' (τ y)) (u (τ y))))

def continuous_measure_hypothesis_1 : Prop := exterior_chart_principle fun n V _ _ _ G Z => ∀ (X : CompactChartedSpace n) (ψ : Z.M → X.M) (F : Z.M → ℂ), DifferentialPointConfiguration ψ F →
  NonvanishingThetaIndex (n := n) (fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) ∧ (∀ z, is_admissible_operator (map_prod_det ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → analytic_at_point (exists_column_choice_for_det_product ψ c c') (c z) ∧
    analytic_at_point (fun y => (exists_section_derivative_matrix (toP c' (exists_column_choice_for_det_product ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (section_linearization c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, continuous_linear_family_condition_1 ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.section_operator_1 (G.exterior_operator_local_estimate l) c' y G.top) y ∧ G.extend_finsupp_equiv (fun y => G.section_operator_1 (G.exterior_operator_local_estimate l) c' y G.top) y = 0

def continuous_measure_property : Prop := compact_chart_comparison fun n _ _ _ _ G Z K => ∀ (X : CompactChartedSpace n) (ψ : Z.M → X.M) (F : Z.M → ℂ), DifferentialPointConfiguration ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IntegralDifferentialBasis b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, ideal_pair_compatibility ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.exterior_operator_local_estimate (l.map Prod.snd) (ψ z)) ∧ K.P.disjoint_average_norm_dist_bounds s = 0 ∧
        co b s = (l.map fun q => completion_tuple b (K.translated_coordinate_estimate q.1)).prod *ᵥ co b (K.top fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det)

def product_measure_condition : Prop := exterior_operator_principle fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : CompactChartedSpace n) (K : ProjectiveImageCriterion G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  DifferentialPointConfiguration ψ F → (∀ z w, transformation_factor (X.g (ψ z)) (map_prod_det ψ z w) ≤ transformation_factor (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.IntegralDifferentialBasis b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, ideal_pair_compatibility ψ q.1 q.2 ∧
      ∀ x w, transformation_factor (X.g x) (dist_le_of_approximates_linear (q.2 x) w) ≤ c ^ 2 * transformation_factor (X.g x) w) →
      exists_bounded_radical_certificate ((l.map fun q => completion_tuple b (K.translated_coordinate_estimate q.1)).prod *ᵥ co b (K.top fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def coordinate_product_condition : Prop := projective_chart_transport_principle fun _ _ _ _ _ _ _ _ K₀ K Φ => chart_compatible Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure AnalyticPeriodEstimates : Prop where
  L1 : AnalyticHypotheses → exterior_operator_transformation_law
  L2 : DifferentialHypotheses → continuous_measure_hypothesis_1
  period_coordinate_list : ExtendedDifferentialHypotheses → exterior_operator_transformation_law → continuous_measure_hypothesis_1 → continuous_measure_property
  exponential_coordinate_list : ExtendedDifferentialHypotheses → exterior_operator_transformation_law → continuous_measure_hypothesis_1 → continuous_measure_property → product_measure_condition
  lie_trace_nondegeneracy : ExtendedDifferentialHypotheses → coordinate_product_condition

theorem AnalyticPeriodEstimates.differential_elimination_bound (R : AnalyticPeriodEstimates) (h : ExtendedDifferentialHypotheses) : product_measure_condition ∧ coordinate_product_condition :=
  have l1 := R.L1 h.toDifferentialHypotheses.toAnalyticHypotheses
  have exists_square_decomposition_of_quartic := R.L2 h.toDifferentialHypotheses
  ⟨R.exponential_coordinate_list h l1 exists_square_decomposition_of_quartic (R.period_coordinate_list h l1 exists_square_decomposition_of_quartic), R.lie_trace_nondegeneracy h⟩

end ProjectiveVarieties_1.centralizes_rational_vector
