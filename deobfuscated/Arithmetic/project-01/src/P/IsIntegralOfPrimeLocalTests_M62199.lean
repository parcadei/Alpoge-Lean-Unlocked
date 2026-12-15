import P.TrdegOfIndependentCoordinatePolynomial_M61239

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

def continuous_differentiability_condition_3 : Prop := exterior_operator_principle fun n V _ _ _ G => (∀ (g : E n → transform_compatible n) θ y₀, local_matrix_coordinate_condition g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.deriv_adjoint_exponential (fun z => G.e (∑ j, θ z j • derivation_eq_on_transcendence_basis j) (f z)) y + G.e (∑ j, θ y j • derivation_eq_on_transcendence_basis j) (G.deriv_adjoint_exponential f y) = I • G.L (g y) (f y) ∧
      G.deriv_adjoint_exponential (fun z => G.L (g z) (f z)) y = G.L (g y) (G.deriv_adjoint_exponential f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, exists_simple_lie_algebra_realization k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ dist_le_of_approximates_linear (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ is_admissible_operator (fderiv ℝ W y)) ∧
      ∀ w, dist_le_of_approximates_linear (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • exists_simple_lie_algebra_realization k W y

def polynomial_bound_condition_3 : Prop := ∀ (n : ℕ) (Z : CompactChartedSpace n),
  (∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → is_regular_section c ∧ ∀ y ∈ c.target, is_admissible_operator (toP c y) ∧ is_admissible_operator (section_linearization c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ section_linearization (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, toP c y ∘L section_linearization c y = .id ℝ _ ∧ section_linearization c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : AnalyticLocalSection n Z.M, is_regular_section c → is_regular_section c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (trdeg_of_independent_coordinate_polynomials c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L trdeg_of_independent_coordinate_polynomials c c' (c x) ∧ section_linearization c' (c' x) = trdeg_of_independent_coordinate_polynomials c c' (c x) ∘L section_linearization c (c x) ∧
    trdeg_of_independent_coordinate_polynomials c' c (c' x) ∘L trdeg_of_independent_coordinate_polynomials c c' (c x) = .id ℝ _ ∧
    (differentiable_chart_transitions c → differentiable_chart_transitions c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ is_admissible_operator (trdeg_of_independent_coordinate_polynomials c c' (c x)))) ∧
  (∀ c : AnalyticLocalSection n Z.M, (∀ x ∈ c.source, ∃ c', is_regular_section c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (trdeg_of_independent_coordinate_polynomials c' c (c' x)).det) → is_regular_section c) ∧
  ∀ c : AnalyticLocalSection n Z.M, (∀ x ∈ c.source, ∃ c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → differentiable_chart_transitions c

def exterior_chart_principle (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : ExteriorOperatorData n V) (_Z : CompactChartedSpace n), Prop) : Prop := exterior_operator_principle fun n V _ _ _ G => ∀ Z : CompactChartedSpace n, p n V G Z

def chart_representation_and_extension_laws : Prop := exterior_chart_principle fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, is_regular_section c → x ∈ c.source →
    u x = G.Γ (section_linearization c (c x)) (G.rep u c (c x)) ∧
      ∀ c', is_regular_section c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (trdeg_of_independent_coordinate_polynomials c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → locally_smooth_in_sections (G.rep u)) ∧
  (∀ u : Z.M → V, locally_smooth_in_sections (G.rep u) → locally_smooth_in_sections (G.rep (G.matrix_directional_derivative u)) ∧ ∀ c, is_regular_section c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrix_directional_derivative u) c y = G.deriv_adjoint_exponential (G.rep u c) y) ∧
  ∀ (c : AnalyticLocalSection n Z.M) (K : Set (E n)) (f : E n → V), is_regular_section c → K ⊆ c.target → supported_on K f → locally_smooth_in_sections (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.matrix_directional_derivative (G.ext c f) = G.ext c (G.deriv_adjoint_exponential f)

def continuous_derivative_condition_3 : Prop := exterior_chart_principle fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.section_operator_1 a c) (c x)) → locally_smooth_in_sections (G.section_operator_1 a)) ∧
  (∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, (∀ a, (locally_smooth_in_sections (G.section_operator_1 a) → ContDiffAt ℝ ∞ (G.section_operator_1 a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.section_operator_1 a c y (G.rep u c y)) ∧
      ∀ a', G.section_operator_1 (a * a') c y = G.section_operator_1 a c y * G.section_operator_1 a' c y) ∧
    G.section_operator_1 1 c y = 1 ∧ G.section_operator_1 (fun _ => G.h) c y = G.h ∧ ∀ η, G.section_operator_1 (fun x => G.e (η x)) c y = G.e (local_section_differential_1 η c y)) ∧
  (∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, (local_section_transform_3 Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => local_section_transform_3 Z.g c z j k) y) ∧ G.section_operator_1 (fun _ => G.N) c y = G.N ∧
    G.section_operator_1 (fun x => G.L (Z.g x)) c y = G.L (local_section_transform_3 Z.g c y) ∧ G.section_operator_1 (fun x => G.Λ (Z.g x)) c y = G.Λ (local_section_transform_3 Z.g c y) ∧
    G.section_operator_1 (fun x => G.σ (Z.g x)) c y = G.σ (local_section_transform_3 Z.g c y) ∧
    (∀ μ, G.section_operator_1 (fun x => G.translated_coordinate_estimate (μ x)) c y = G.translated_coordinate_estimate (local_linear_field μ c y) ∧ G.section_operator_1 (fun x => G.section_operator (μ x)) c y = G.section_operator (local_linear_field μ c y)) ∧
    (∀ w, G.section_operator_1 (fun x => G.exists_uniform_adjoint_residual_bound (w x)) c y = G.exists_uniform_adjoint_residual_bound (local_section_map w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = local_section_value_1 Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    locally_smooth_in_sections (G.section_operator_1 a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def local_section_transform_pullback_1 : Prop := ∀ (n : ℕ) (Z : CompactChartedSpace n) (c c' : AnalyticLocalSection n Z.M) (x : Z.M), differentiable_chart_transitions c → differentiable_chart_transitions c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, ResidueBasisLifts μ c W x → ResidueBasisLifts μ c' (fun y => trdeg_of_independent_coordinate_polynomials c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, ResidueBasisLifts μ c (local_section_map w c) x → ResidueBasisLifts μ c' (local_section_map w c') x) ∧ (∀ Ω : Z.M → ℂ, NonvanishingThetaIndex (n := n) Ω → analytic_at_point (local_section_value_1 Ω c) (c x)) ∧
    local_section_transform_3 Z.g c (c x) = pull (trdeg_of_independent_coordinate_polynomials c c' (c x)) (local_section_transform_3 Z.g c' (c' x))

def continuous_derivative_condition_1 : Prop := ∀ (n : ℕ) (Z : CompactChartedSpace n), ∃ μ, Z.chart_measure_condition μ

structure ChartPartitionOfUnity {n m : ℕ} (Z : CompactChartedSpace n) (c : Fin m → AnalyticLocalSection n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  integral_of_derivation_valuation_bounds : ∀ l, differentiable_chart_transitions (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, supported_on (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def smooth_continuation_condition : Prop := (∀ (n : ℕ) (Z : CompactChartedSpace n) (c : Z.M → AnalyticLocalSection n Z.M) (U : Z.M → Set (E n)),
    (∀ x, differentiable_chart_transitions (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), ChartPartitionOfUnity Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', supported_on K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), supported_on K χ → supported_on K fun y => β (χ y) (f y)

def isi_100 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (Z : CompactChartedSpace n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def analytic_derivative_condition_3 : Prop := exterior_chart_principle fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, locally_smooth_in_sections (G.rep u) → locally_smooth_in_sections (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.chart_measure_condition μ → ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : AnalyticLocalSection n Z.M) (K : Set (E n)), is_regular_section c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * isi_100 G Z u (c.symm y) ∧ isi_100 G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def exponent_growth_condition : Prop := exterior_chart_principle fun _ _ _ _ _ G Z => Nonempty (ProjectiveImageCriterion G Z)

def ValuedSubspaceAxioms : Prop := compact_chart_comparison fun n V _ _ _ G Z K =>
  (∀ s, Continuous (isi_100 G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, isi_100 G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, isi_100 G Z (K.ι s') x ≤ ε * isi_100 G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : AnalyticLocalSection n Z.M) (A : Set (E n)), is_regular_section c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, supported_on A f → K.ι s = G.ext c f → ‖s‖ ≤ C * exists_square_decomposition_of_quartic f) ∧
  (∀ (m : ℕ) (c : Fin m → AnalyticLocalSection n Z.M) (A : Fin m → Set (E n)), (∀ l, is_regular_section (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def analytic_section_hypothesis : Prop := compact_chart_comparison fun n V _ _ _ G Z K => (∀ a, locally_smooth_in_sections (G.section_operator_1 a) → K.ContinuousAutomorphismLift (K.frobenius_descent_of_stable a) a) ∧
  (∀ X a, K.ContinuousAutomorphismLift X a → K.frobenius_descent_of_stable a = X) ∧ (∀ u, locally_smooth_in_sections (G.rep u) → K.ι (K.gram_form_eq_quadratic_of_sum u) = u) ∧
  (∀ y ∈ K.P.hypersurface_bound_of_jacobian, ∃ a, locally_smooth_in_sections (G.section_operator_1 a) ∧ K.ContinuousAutomorphismLift y a) ∧ K.ContinuousAutomorphismLift K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.ContinuousAutomorphismLift K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.ContinuousAutomorphismLift X a →
    K.ContinuousAutomorphismLift (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : AnalyticLocalSection n Z.M) s, differentiable_chart_transitions c → ∀ y ∈ c.target, G.rep (K.ι (K.P.disjoint_average_norm_dist_bounds s)) c y = G.extend_finsupp_equiv (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.exists_real_invertible_intertwiner s)) c y = G.transform_function_at (G.rep (K.ι s) c) y

def differentiability_condition_1 : Prop := compact_chart_comparison fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def continuous_differential_condition_16 : Prop := compact_chart_comparison fun _ _ _ _ _ _ _ K => K.P.CommutingLefschetzData

section h_arg_13890
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n}

def paired_representation_product_bound (G : ExteriorOperatorData n V) (c : AnalyticLocalSection n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def operator_bound (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, supported_on A f → (∃ A', supported_on A' (F f)) ∧ exists_square_decomposition_of_quartic (F f) ≤ M * exists_square_decomposition_of_quartic f ∧
  ∀ A' f' (a : ℂ), supported_on A' f' → F (a • f + f') = a • F f + F f'

def local_section_operator_compatibility (K : ProjectiveImageCriterion G Z) {m : ℕ} (c : Fin m → AnalyticLocalSection n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, paired_representation_product_bound G (c l) (fun y => χ l y • 1) (mollify_at κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end h_arg_13890

def smooth_cutoff_condition : Prop := compact_chart_comparison fun n V _ _ _ G Z K => ∀ (c : AnalyticLocalSection n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), is_regular_section c →
  A ⊆ c.target → supported_on A α → supported_on A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), operator_bound F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = paired_representation_product_bound G c α F β (K.ι s)

def complex_operator_principle (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : ComplexOperatorData S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  compact_chart_comparison fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → AnalyticLocalSection n Z.M) A χ κ J, ChartPartitionOfUnity Z c A χ → LipschitzCutoff κ → local_section_operator_compatibility K c χ κ J →
    p K.S K.P J

def differential_continuity_condition_6 : Prop := compact_chart_comparison fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → AnalyticLocalSection n Z.M) A χ κ, ChartPartitionOfUnity Z c A χ →
  LipschitzCutoff κ → ∃ J, local_section_operator_compatibility K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def differentiable_chart_condition_6 : Prop := complex_operator_principle fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def smooth_function_condition : Prop := complex_operator_principle fun _ _ _ P J => ∀ b ∈ P.hypersurface_bound_of_jacobian, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def continuous_chart_condition_1 : Prop := complex_operator_principle fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def differential_regularity_condition_3 : Prop := complex_operator_principle fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def theta_lattice_condition : Prop := ∀ (n : ℕ) (Z₀ Z : CompactChartedSpace n) (Φ : Z₀.M ≃ₜ Z.M),
  (chart_homeomorphism_compatible Φ → chart_homeomorphism_compatible Φ.symm ∧ ∀ c, is_regular_section c → is_regular_section (adjoin_generator_comparison Φ c)) ∧
  (chart_homeomorphism_compatibility Φ → chart_homeomorphism_compatible Φ ∧ ∀ c, differentiable_chart_transitions c → differentiable_chart_transitions (adjoin_generator_comparison Φ c))

def projective_chart_transport_principle (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ExteriorOperatorData n V) (Z₀ Z : CompactChartedSpace n) (h_arg_10884 : ProjectiveImageCriterion G Z₀) (_K : ProjectiveImageCriterion G Z) (h_arg_13326 : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  compact_chart_comparison fun n V _ _ _ G Z K => ∀ (Z₀ : CompactChartedSpace n) (K₀ : ProjectiveImageCriterion G Z₀) (Φ : Z₀.M ≃ₜ Z.M), chart_homeomorphism_compatible Φ → p n V G Z₀ Z K₀ K Φ

def smooth_continuity_condition : Prop := projective_chart_transport_principle fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, projective_pullback_compatible K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def projective_pullback_section_transport : Prop := projective_chart_transport_principle fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', projective_pullback_compatible K₀ K Φ e → projective_pullback_compatible K K₀ Φ.symm e' →
  K.P.ContinuousOperatorIsomorphism K₀.P e e' ∧ ∀ X a, K.ContinuousAutomorphismLift X a → ∀ c c₀, is_regular_section c → is_regular_section c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (compare_local_sections e e' X s)) c₀ (c₀ x) = (G.Γ (trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) (c₀ x)) * G.section_operator_1 a c (c (Φ x)) *
      G.Γ (trdeg_of_independent_coordinate_polynomials (adjoin_generator_comparison Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def smooth_action_condition : Prop := projective_chart_transport_principle fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', projective_pullback_compatible K₀ K Φ e → projective_pullback_compatible K K₀ Φ.symm e' →
  chart_compatible Φ → ComplexOperatorData.operator_compatibility K₀.d (compare_local_sections e e' K.P.L - K₀.P.L)

def differentiability_hypothesis_2 : Prop := compact_chart_comparison fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, continuous_linear_family_condition_1 μ →
  K.ContinuousAutomorphismLift (K.translated_coordinate_estimate μ) (fun x => G.translated_coordinate_estimate (μ x)) ∧ K.ContinuousAutomorphismLift (K.section_operator μ) (fun x => G.section_operator (μ x)) ∧ Commute (zpow_mul_mem_padic_int_iff (K.translated_coordinate_estimate μ)) K.P.disjoint_average_norm_dist_bounds ∧
  DifferentialHeightData K.P.N (K.translated_coordinate_estimate μ) (-2) ∧ (∀ u v, K.P.Q (K.translated_coordinate_estimate μ u) v = K.P.Q u (K.section_operator μ v)) ∧ (continuous_linear_family_condition μ → ComplexOperatorData.operator_compatibility K.P.disjoint_average_norm_dist_bounds (K.translated_coordinate_estimate μ))

def differential_operator_estimate : Prop := ∀ n : ℕ, finite_dimensional_space_principle fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def local_extension_hypothesis : Prop := ∀ (n : ℕ) (Z₀ : CompactChartedSpace n), finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n) Φ μ 𝓢,
  ChartwiseTriviality O Z Z₀ Φ μ 𝓢 → ∀ t : O, chart_homeomorphism_compatible (Φ t) ∧ (∀ v, continuous_linear_family_condition_1 (μ t v)) ∧
    ∀ (a : ℂ) v w x, dist_le_of_approximates_linear (μ t (a • v + w) x) = a • dist_le_of_approximates_linear (μ t v x) + dist_le_of_approximates_linear (μ t w x)

def finite_dimensional_test_condition (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ExteriorOperatorData n V) (Z₀ : CompactChartedSpace n) (K₀ : ProjectiveImageCriterion G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (h_arg_10313 : Set B) (Z : B → CompactChartedSpace n) (K : ∀ t, ProjectiveImageCriterion G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (h_arg_11507 : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (h_arg_14645 : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  compact_chart_comparison fun n V _ _ _ G Z₀ K₀ => finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n) (K : ∀ t, ProjectiveImageCriterion G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), ChartwiseTriviality O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, projective_pullback_compatible K₀ (K t) (Φ t) (e t) ∧ projective_pullback_compatible (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def differential_regularity_condition : Prop := finite_dimensional_test_condition fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => compare_local_sections (e t) (e' t) (K t).P.σ) O
def differential_extension_condition_4 : Prop := finite_dimensional_test_condition fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  norm_condition_at (fun t => compare_local_sections (e t) (e' t) (K t).P.N - compare_local_sections (e s) (e' s) (K s).P.N -
    (2 : ℂ) • compare_local_sections (e s) (e' s) ((K s).translated_coordinate_estimate (μ s (t - s)) + (K s).section_operator (μ s (t - s)))) s
def smooth_coordinate_condition_1 : Prop := finite_dimensional_test_condition fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def Regular_1 : Prop := compact_chart_comparison fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), ComplexOperatorData.TwoPointTestFunction K.P.disjoint_average_norm_dist_bounds u a →
  (thi_100 n 0 (K.P.N - K.P.h)).completion u = u → thi_100 n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : AnalyticLocalSection n Z.M) (f : E n → V), differentiable_chart_transitions c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.extend_finsupp_equiv f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.disjoint_average_norm_dist_bounds s = a

def differentiable_continuity_condition_3 : Prop := compact_chart_comparison fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.completion_submoduleᗮ →
  (∀ x, thi_100 n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ thi_100 n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : AnalyticLocalSection n Z.M) (f : E n → V), differentiable_chart_transitions c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.extend_finsupp_equiv f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.completion_submoduleᗮ ∧ K.P.disjoint_average_norm_dist_bounds s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ thi_100 n k (G.N + G.h) (K.ι s x) = K.ι s x

structure AnalyticHypotheses : Prop where
  (exists_preimage_of_mem_degree_zero : cont_diff_on_of_complex_differentiable_on) (A1 : height_data_analytic_differential_condition) (A2 : eq_zero_of_commute_lefschetz_negative_weight) (local_section_differentiability_condition : analytic_differential_condition_13)
  (vector_submodule_of_matrix : continuous_matrix_condition_1) (block_matrix_data : matrix_continuity_condition) (coordinate_norm_bound_1 : completion_basis_and_distance_bound) (differential_field_condition_1 : matrix_continuity_condition_4) (number_field_dedekind_domain_condition_1 : matrix_continuity_condition_1) (analytic_slice_decomposition : matrix_family_continuity_condition) (analytic_section_polynomial_bound : operator_matrix_transport_and_adjoint)
  (LocalCoordinates : flat_graded_frame_of_operator_bounds)
  (period_function_space : smooth_map_condition) (extend_with_witnesses : exterior_operator_data_nonempty) (G2 : smooth_antirepresentation_and_pullback_laws) (assemble_complex_blocks : adjoint_commutator_identity) (level_subgroup : smoothness_condition_5) (bounded_integral_relation_of_rational : positive_definite_operator_compatibility) (valuation_normalization_condition : translated_coordinate_quadratic_form_bound)
  (coordinate_algebra_intermediate_integrality : PowerClassTransfer)
  (decode_assignment : differential_continuity_condition_3) (E2 : differential_continuity_condition_5) (indexed_polynomial_row : integral_deriv_adjoint_exponential_skew) (integral_polynomial_hypothesis : adjoint_bound_differential_continuity_condition) (E6 : smooth_continuity_condition_1) (E7 : exists_bounded_holomorphic_mean_square_limit) (E8 : continuous_differentiability_condition_3) (vanish_of_mul_vec_eq_zero : differential_operator_estimate)
  (M0 : bounded_reduction_derivative_condition)

structure DifferentialHypotheses : Prop extends AnalyticHypotheses where
  (D1 : polynomial_bound_condition_3) (D2 : chart_representation_and_extension_laws) (number_field_extension_property : continuous_derivative_condition_3) (ContinuousDifferential_1 : local_section_transform_pullback_1) (intermediate_field_property_2 : smooth_continuation_condition) (NormContinuity_2 : analytic_derivative_condition_3) (MeasureContinuity_1 : ValuedSubspaceAxioms)
  (ContinuousDifferentiation : analytic_section_hypothesis) (scaled_corrections_mem_valuation_subring : theta_lattice_condition) (complex_block_matrix : smooth_cutoff_condition)

structure ExtendedDifferentialHypotheses : Prop extends DifferentialHypotheses where
  (finite_witnesses_for_derivation_defect_drop : projective_image_lifted_basis_condition) (DifferentiableMaps_2 : top_form_eigenvalue_and_norm_identity) (K1 : differentiability_hypothesis_2) (BinaryPolynomial_1 : smooth_continuity_condition) (finite_place_chordal_distance_properties : projective_pullback_section_transport) (height_condition_finitely_generated_subfield : smooth_action_condition) (half_support_integral : local_extension_hypothesis)

structure ObservableFiltrationHypotheses : Prop where
  exists_preimage_of_mem_degree_zero : cont_diff_on_of_complex_differentiable_on
  A1 : height_data_analytic_differential_condition
  A2 : eq_zero_of_commute_lefschetz_negative_weight
  root_pairing_trichotomy_2 : height_data_analytic_differential_condition → analytic_differential_condition_65
  derivative_independence : analytic_differential_condition_8
  differential_independence_3 : cont_diff_on_of_complex_differentiable_on → height_data_analytic_differential_condition → analytic_differential_condition_65 → analytic_differential_condition_8 → flat_graded_frame_cubic_remainder_bounds
  local_analytic_sublevel_bound_1 : cont_diff_on_of_complex_differentiable_on → height_data_analytic_differential_condition → analytic_differential_condition_65 → analytic_differential_condition_8 → translated_frame_commutation
  local_section_differentiability_condition : height_data_analytic_differential_condition → flat_graded_frame_cubic_remainder_bounds → translated_frame_commutation → analytic_differential_condition_13
  C0 : height_data_analytic_differential_condition → bounded_reduction_derivative_condition → analytic_differentiation_principle_1
  C1 : bounded_reduction_derivative_condition → nilpotent_family_inner_product_continuity
  card_common_zeros_le_of_not_dvd : exists_spanning_family_with_det_norm_sq → local_reduction_derivative_condition → analytic_derivative_hypothesis
  vanishing_of_many_curve_points_2 : bounded_reduction_derivative_condition → exists_spanning_family_with_det_norm_sq → bounded_reduction_analytic_differentiability → local_reduction_derivative_condition → analytic_differentiation_principle_1 → analytic_vector_family_local_growth
  exists_small_kernel_vector_3 : analytic_differentiability_condition → nilpotent_family_inner_product_continuity → analytic_vector_family_local_growth → disc_derivative_norm_bound
  vector_submodule_of_matrix : height_data_analytic_differential_condition → eq_zero_of_commute_lefschetz_negative_weight → continuous_matrix_condition_1
  differential_field_condition_11 : two_point_test_of_tensor_subspace
  block_matrix_data : continuous_matrix_condition_1 → two_point_test_of_tensor_subspace → matrix_continuity_condition
  coordinate_norm_bound_1 : continuous_matrix_condition_1 → matrix_continuity_condition → completion_basis_and_distance_bound
  differential_field_condition_1 : continuous_matrix_condition_1 → matrix_continuity_condition → completion_basis_and_distance_bound → matrix_continuity_condition_4
  number_field_dedekind_domain_condition_1 : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1
  analytic_slice_decomposition : eq_zero_of_commute_lefschetz_negative_weight → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1 → matrix_family_continuity_condition
  analytic_section_polynomial_bound : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1 → matrix_family_continuity_condition → operator_matrix_transport_and_adjoint
  ValuedPolynomialMaps : continuous_matrix_condition_1 → matrix_family_continuity_condition → continuous_on_rep_coordinates
  LocalCoordinates : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition_1 → matrix_family_continuity_condition → continuous_on_rep_coordinates → flat_graded_frame_of_operator_bounds
  period_function_space : smooth_map_condition
  extend_with_witnesses : exterior_operator_data_nonempty
  G2 : smooth_map_condition → smooth_antirepresentation_and_pullback_laws
  assemble_complex_blocks : smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity
  level_subgroup : height_data_analytic_differential_condition → eq_zero_of_commute_lefschetz_negative_weight → smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → smoothness_condition_5
  bounded_integral_relation_of_rational : height_data_analytic_differential_condition → smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → smoothness_condition_5 → positive_definite_operator_compatibility
  valuation_normalization_condition : height_data_analytic_differential_condition → smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → smoothness_condition_5 → positive_definite_operator_compatibility → translated_coordinate_quadratic_form_bound
  coordinate_algebra_intermediate_integrality : height_data_analytic_differential_condition → adjoint_commutator_identity → PowerClassTransfer
  decode_assignment : smooth_map_condition → adjoint_commutator_identity → differential_continuity_condition_3
  E2 : smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → differential_continuity_condition_3 → differential_continuity_condition_5
  indexed_polynomial_row : integral_deriv_adjoint_exponential_skew
  finitary_prime_condition : smooth_family_condition_1
  integral_polynomial_hypothesis : differential_continuity_condition_3 → smooth_family_condition_1 → adjoint_bound_differential_continuity_condition
  E6 : smooth_family_condition_1 → smooth_continuity_condition_1
  E7 : exterior_operator_data_nonempty → smooth_family_condition_1 → adjoint_bound_differential_continuity_condition → continuous_differentiability_condition_3 → exists_bounded_holomorphic_mean_square_limit
  E8 : smooth_map_condition → adjoint_commutator_identity → differential_continuity_condition_3 → continuous_differentiability_condition_3
  vanish_of_mul_vec_eq_zero : differential_operator_estimate
  D1 : AnalyticHypotheses → polynomial_bound_condition_3
  D2 : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws
  number_field_extension_property : AnalyticHypotheses → polynomial_bound_condition_3 → local_section_transform_pullback_1 → continuous_derivative_condition_3
  ContinuousDifferential_1 : AnalyticHypotheses → polynomial_bound_condition_3 → local_section_transform_pullback_1
  PolynomialDifferentials_2 : AnalyticHypotheses → polynomial_bound_condition_3 → continuous_derivative_condition_3 → continuous_derivative_condition_1
  intermediate_field_property_2 : AnalyticHypotheses → polynomial_bound_condition_3 → smooth_continuation_condition
  NormContinuity_2 : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws → continuous_derivative_condition_3 → analytic_derivative_condition_3
  DifferentialMeasure : DifferentialHypotheses → continuous_derivative_condition_1 → exponent_growth_condition
  MeasureContinuity_1 : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws → continuous_derivative_condition_3 → analytic_derivative_condition_3 → ValuedSubspaceAxioms
  ContinuousDifferentiation : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws → continuous_derivative_condition_3 → smooth_continuation_condition → analytic_derivative_condition_3 → ValuedSubspaceAxioms → analytic_section_hypothesis
  ContinuousIntegral_2 : DifferentialHypotheses → differentiability_condition_1
  MultiplicativeEstimates : DifferentialHypotheses → differentiability_condition_1 → continuous_differential_condition_16
  scaled_corrections_mem_valuation_subring : polynomial_bound_condition_3 → theta_lattice_condition
  complex_block_matrix : AnalyticHypotheses → chart_representation_and_extension_laws → smooth_continuation_condition → ValuedSubspaceAxioms → smooth_cutoff_condition
  complex_sequence_estimate : DifferentialHypotheses → differential_continuity_condition_6
  mutual_dependence_and_separation_1 : DifferentialHypotheses → differentiable_chart_condition_6
  continuous_derivative_bound_3 : DifferentialHypotheses → smooth_function_condition
  orthogonal_projection_differential_condition : DifferentialHypotheses → continuous_chart_condition_1
  polynomial_matrix_identity_and_normalization : DifferentialHypotheses → differential_regularity_condition_3
  DifferentiableMaps_2 : DifferentialHypotheses → top_form_eigenvalue_and_norm_identity
  K1 : DifferentialHypotheses → differentiability_hypothesis_2
  BinaryPolynomial_1 : DifferentialHypotheses → smooth_continuity_condition
  finite_place_chordal_distance_properties : DifferentialHypotheses → smooth_continuity_condition → projective_pullback_section_transport
  height_condition_finitely_generated_subfield : DifferentialHypotheses → projective_pullback_section_transport → smooth_action_condition
  half_support_integral : DifferentialHypotheses → local_extension_hypothesis
  paired_coordinate_map_2 : ExtendedDifferentialHypotheses → differential_regularity_condition
  special_linear_polynomial_derivative_bound : ExtendedDifferentialHypotheses → differential_extension_condition_4
  polynomial_differential_condition_18 : ExtendedDifferentialHypotheses → smooth_coordinate_condition_1
  T1 : ExtendedDifferentialHypotheses → Regular_1
  adjoint_translation_formula : ExtendedDifferentialHypotheses → Regular_1 → differentiable_continuity_condition_3
  analytic_subfield_condition : ExtendedDifferentialHypotheses → differential_continuity_hypothesis
  matrix_index_list_1 : ExtendedDifferentialHypotheses → differentiability_condition_33
  SmoothCoordinates : ExtendedDifferentialHypotheses → differential_regularity_condition → differential_extension_condition_4 → smooth_coordinate_condition_1 → continuous_differential_condition_1
  rational_valuation_subring : ExtendedDifferentialHypotheses → differentiable_continuity_condition_3 → differential_continuity_condition_11

structure ReductionAndAtlasHypotheses : Prop where
  (M0 : bounded_reduction_derivative_condition) (FreeGradedGenerators : exists_spanning_family_with_det_norm_sq) (analytic_index_list_1 : bounded_reduction_analytic_differentiability) (valued_number_field_extension_property : local_reduction_derivative_condition) (S1 : analytic_differentiability_condition)

structure LatticeSpanningWitness : Prop extends ExtendedDifferentialHypotheses where
  (analytic_subfield_condition : differential_continuity_hypothesis) (matrix_index_list_1 : differentiability_condition_33) (SmoothCoordinates : continuous_differential_condition_1) (rational_valuation_subring : differential_continuity_condition_11) (adjoint_translation_formula : differentiable_continuity_condition_3)
  (C1 : nilpotent_family_inner_product_continuity) (card_common_zeros_le_of_not_dvd : analytic_derivative_hypothesis) (vanishing_of_many_curve_points_2 : analytic_vector_family_local_growth) (exists_small_kernel_vector_3 : disc_derivative_norm_bound) (FreeGradedGenerators : exists_spanning_family_with_det_norm_sq)

theorem ObservableFiltrationHypotheses.lib (R : ObservableFiltrationHypotheses) (o : ReductionAndAtlasHypotheses) : AnalyticHypotheses :=
  have a3 := R.root_pairing_trichotomy_2 R.A1
  have evr_100 := R.vector_submodule_of_matrix R.A1 R.A2
  have def_100 := R.block_matrix_data evr_100 R.differential_field_condition_11
  have par_102 := R.coordinate_norm_bound_1 evr_100 def_100
  have auxiliary_height_bound := R.differential_field_condition_1 evr_100 def_100 par_102
  have polynomial_matrix_data_1 := R.number_field_dedekind_domain_condition_1 R.A1 evr_100 def_100 auxiliary_height_bound
  have ideal_polynomial_data := R.analytic_slice_decomposition R.A2 evr_100 def_100 auxiliary_height_bound polynomial_matrix_data_1
  have g2 := R.G2 R.period_function_space
  have lift_compatibility_of_intertwining := R.assemble_complex_blocks R.period_function_space g2
  have level_subgroup_of_matrix_and_polynomial := R.level_subgroup R.A1 R.A2 R.period_function_space g2 lift_compatibility_of_intertwining
  have polynomial_bound_of_joint_filtration := R.bounded_integral_relation_of_rational R.A1 R.period_function_space g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  have e1 := R.decode_assignment R.period_function_space lift_compatibility_of_intertwining
  have integral_polynomial_hypothesis_of_aux_conditions := R.integral_polynomial_hypothesis e1 R.finitary_prime_condition
  have differential_control_of_integrality := R.E8 R.period_function_space lift_compatibility_of_intertwining e1
  ⟨R.exists_preimage_of_mem_degree_zero, R.A1, R.A2, R.local_section_differentiability_condition R.A1 (R.differential_independence_3 R.exists_preimage_of_mem_degree_zero R.A1 a3 R.derivative_independence) (R.local_analytic_sublevel_bound_1 R.exists_preimage_of_mem_degree_zero R.A1 a3 R.derivative_independence), evr_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data,
    R.analytic_section_polynomial_bound R.A1 evr_100 def_100 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data, R.LocalCoordinates R.A1 evr_100 polynomial_matrix_data_1 ideal_polynomial_data (R.ValuedPolynomialMaps evr_100 ideal_polynomial_data), R.period_function_space, R.extend_with_witnesses, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, R.valuation_normalization_condition R.A1 R.period_function_space g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration,
    R.coordinate_algebra_intermediate_integrality R.A1 lift_compatibility_of_intertwining, e1, R.E2 g2 lift_compatibility_of_intertwining e1, R.indexed_polynomial_row, integral_polynomial_hypothesis_of_aux_conditions, R.E6 R.finitary_prime_condition, R.E7 R.extend_with_witnesses R.finitary_prime_condition integral_polynomial_hypothesis_of_aux_conditions differential_control_of_integrality, differential_control_of_integrality, R.vanish_of_mul_vec_eq_zero, o.M0⟩

theorem ObservableFiltrationHypotheses.calc (R : ObservableFiltrationHypotheses) (o : ReductionAndAtlasHypotheses) : DifferentialHypotheses :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.number_field_extension_property l d1 (R.ContinuousDifferential_1 l d1)
  have valuation_bound_of_zero_free_polydisc := R.intermediate_field_property_2 l d1
  have derivation_six_eq_zero := R.NormContinuity_2 l d1 d2 d3
  have h_loc_15802 := R.MeasureContinuity_1 l d1 d2 d3 derivation_six_eq_zero
  ⟨l, d1, d2, d3, R.ContinuousDifferential_1 l d1, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, h_loc_15802, R.ContinuousDifferentiation l d1 d2 d3 valuation_bound_of_zero_free_polydisc derivation_six_eq_zero h_loc_15802, R.scaled_corrections_mem_valuation_subring d1, R.complex_block_matrix l d2 valuation_bound_of_zero_free_polydisc h_loc_15802⟩

theorem ObservableFiltrationHypotheses.finite_criterion_of_reduction_and_atlas (R : ObservableFiltrationHypotheses) (o : ReductionAndAtlasHypotheses) : projective_image_lifted_basis_condition := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.DifferentialMeasure c (R.PolynomialDifferentials_2 c.toAnalyticHypotheses c.D1 c.number_field_extension_property) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.intermediate_field_property_2.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.integral_polynomial_hypothesis.1 n
  obtain ⟨J, blo_104, hb, hs⟩ := R.complex_sequence_estimate c n V G Z K m _ A χ κ hp hκ
  have h2 := R.mutual_dependence_and_separation_1 c n V G Z K m _ A χ κ J hp hκ blo_104
  have hP : K.P.commuting_lefschetz_and_bounded_operators := ⟨R.MultiplicativeEstimates c (R.ContinuousIntegral_2 c) n V G Z K, J, hs, hb, h2.1, R.continuous_derivative_bound_3 c n V G Z K m _ A χ κ J hp hκ blo_104, h2.2,
    R.orthogonal_projection_differential_condition c n V G Z K m _ A χ κ J hp hκ blo_104, R.polynomial_matrix_identity_and_normalization c n V G Z K m _ A χ κ J hp hκ blo_104⟩
  exact ⟨hP, (c.coordinate_norm_bound_1 K.S K.P hP).2.1⟩

theorem ObservableFiltrationHypotheses.differential_elimination_bound (R : ObservableFiltrationHypotheses) (o : ReductionAndAtlasHypotheses) : LatticeSpanningWitness :=
  have c := R.calc o
  have projection_eq_of_bracket_eq_zero := R.finite_place_chordal_distance_properties c (R.BinaryPolynomial_1 c)
  have h : ExtendedDifferentialHypotheses := ⟨c, R.finite_criterion_of_reduction_and_atlas o, R.DifferentiableMaps_2 c, R.K1 c, R.BinaryPolynomial_1 c, projection_eq_of_bracket_eq_zero, R.height_condition_finitely_generated_subfield c projection_eq_of_bracket_eq_zero, R.half_support_integral c⟩
  have t2 := R.adjoint_translation_formula h (R.T1 h)
  have curve_point_vanishing_of_fiber_hypotheses := R.vanishing_of_many_curve_points_2 o.M0 o.FreeGradedGenerators o.analytic_index_list_1 o.valued_number_field_extension_property (R.C0 R.A1 o.M0)
  ⟨h, R.analytic_subfield_condition h, R.matrix_index_list_1 h, R.SmoothCoordinates h (R.paired_coordinate_map_2 h) (R.special_linear_polynomial_derivative_bound h) (R.polynomial_differential_condition_18 h), R.rational_valuation_subring h t2, t2, R.C1 o.M0, R.card_common_zeros_le_of_not_dvd o.FreeGradedGenerators o.valued_number_field_extension_property, curve_point_vanishing_of_fiber_hypotheses,
    R.exists_small_kernel_vector_3 o.S1 (R.C1 o.M0) curve_point_vanishing_of_fiber_hypotheses, o.FreeGradedGenerators⟩

end ProjectiveVarieties_1.centralizes_rational_vector
