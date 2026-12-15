import P.TrdegOfIndependentCoordinatePolynomial_M61239
import P.ExistsRationalIntertwinerOfWeightVanis_M19081

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

variable {n N k : ℕ} {J : Type}

def matrix_family_bilinear_form (x y : E N) : ℂ := star x ⬝ᵥ y
def proj_comp_smul_add (x : E N) : transform_compatible N := Matrix.of fun i j => x i * star (x j) / matrix_family_bilinear_form x x

def analytic_pairing_at (x u u' : E N) : ℂ := matrix_family_bilinear_form u' u / matrix_family_bilinear_form x x - matrix_family_bilinear_form x u * matrix_family_bilinear_form u' x / matrix_family_bilinear_form x x ^ 2

def exists_polynomial_eval_sum_det (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def exists_local_analytic_test (p : E n → E N) (y : E n) : transform_compatible n := Matrix.of fun j l => analytic_pairing_at (p y) (exists_polynomial_eval_sum_det p y j) (exists_polynomial_eval_sum_det p y l)
def wedge_derivative_formula (p : E n → E N) (y : E n) (j : Fin n) : ℂ := matrix_family_bilinear_form (p y) (exists_polynomial_eval_sum_det p y j) / matrix_family_bilinear_form (p y) (p y)
def eval_and_directional_vanish_of_mem_span (p Y : E n → E N) (y : E n) : E n := (fun l => analytic_pairing_at (p y) (Y y) (exists_polynomial_eval_sum_det p y l)) ᵥ* (exists_local_analytic_test p y)⁻¹

def parametrized_analytic_family_condition (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def bounded_relation_complexity_comp (G : J → GeneratedDegreeBound N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def HomogeneousEliminationData (G : J → GeneratedDegreeBound N) (ε : M → transform_compatible N) (c : AnalyticLocalSection n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), parametrized_analytic_family_condition p y ∧ p y ∈ con_100 G ∧ proj_comp_smul_add (p y) = ε (c.symm y) ∧
    ∀ w, bounded_relation_complexity_comp G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def analytic_local_section_condition (ε : M → transform_compatible N) (c : AnalyticLocalSection n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), parametrized_analytic_family_condition p y ∧ proj_comp_smul_add (p y) = ε (c.symm y)

def generated_transform_condition (G : J → GeneratedDegreeBound N) (ε : M → transform_compatible N) : Prop := IsEmbedding ε ∧ Set.range ε = proj_comp_smul_add '' con_100 G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → GeneratedDegreeBound N) (ε : M → transform_compatible N) (c : AnalyticLocalSection n M) (p Y : E n → E N) (x : M) : Prop := differentiable_chart_transitions c ∧ HomogeneousEliminationData G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, bounded_relation_complexity_comp G (p y) (Y y) j + eval (p y) (ξ j) = 0

def bounded_algebraic_relation (d : ℕ) (G ξ : J → GeneratedDegreeBound N) (ε : M → transform_compatible N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : AnalyticLocalSection n M) p x, differentiable_chart_transitions c → HomogeneousEliminationData G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : AnalyticLocalSection n M) p Y x, Loc G ξ ε c p Y x → ResidueBasisLifts μ c (-eval_and_directional_vanish_of_mem_span p Y) x
end

structure HomogeneousMetricData (d : ℕ) (G : J → GeneratedDegreeBound N) (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : generated_transform_condition G ε
  integral_of_derivation_valuation_bounds : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ↔ ∀ x ∈ c.source, ∃ p, HomogeneousEliminationData G ε c p x
  metric : ∀ (c : AnalyticLocalSection n Z.M) p x, differentiable_chart_transitions c → HomogeneousEliminationData G ε c p x → local_section_transform_3 Z.g c =ᶠ[𝓝 (c x)] exists_local_analytic_test p

structure AnalyticSolutionChart (G : E k → J → GeneratedDegreeBound N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  domains_open : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  ana_103 : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ con_100 (G t) ∩ Ω ∧ matrix_family_bilinear_form l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, bounded_relation_complexity_comp (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  exists_theta_mem_mul_with_smul_identity : ∀ t ∈ O, ∀ z ∈ con_100 (G t) ∩ Ω, matrix_family_bilinear_form l z = 1 → L z ∈ D ∧ P (L z, t) = z

def valued_derivation_principle (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → GeneratedDegreeBound N) (Z : E k → CompactChartedSpace n)
    (_ε : ∀ t, (Z t).M → transform_compatible N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → GeneratedDegreeBound N) (Z : E k → CompactChartedSpace n) (ε : ∀ t, (Z t).M → transform_compatible N), ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G →
    (∀ t ∈ U, HomogeneousMetricData d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def elimination_analytic_regularity : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), parametrized_analytic_family_condition p y → (∀ᶠ z in 𝓝 y, parametrized_analytic_family_condition p z) ∧ (exists_local_analytic_test p y).PosDef ∧
  local_matrix_coordinate_condition (exists_local_analytic_test p) (wedge_derivative_formula p) y ∧ (∀ w, transformation_factor (exists_local_analytic_test p y) w = (analytic_pairing_at (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, eval_and_directional_vanish_of_mem_span p Y y = w ↔ ∀ u, analytic_pairing_at (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (eval_and_directional_vanish_of_mem_span p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, exists_simple_lie_algebra_realization l (fun z => matrix_family_bilinear_form (p z) (Y z) / matrix_family_bilinear_form (p z) (p z)) y = ∑ j, eval_and_directional_vanish_of_mem_span p Y y j * exists_local_analytic_test p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (eval_and_directional_vanish_of_mem_span p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), parametrized_analytic_family_condition p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → exists_local_analytic_test p y = pull (fderiv ℝ τ y) (exists_local_analytic_test p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → eval_and_directional_vanish_of_mem_span p' Y' (τ y) = fderiv ℝ τ y (eval_and_directional_vanish_of_mem_span p Y y))

def analytic_regularity_condition_7 : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → GeneratedDegreeBound N) (ε : M → transform_compatible N) (c c' : AnalyticLocalSection n M)
  (p p' : E n → E N) (x : M), (HomogeneousEliminationData G ε c p x → analytic_local_section_condition ε c p x ∧ ∀ᶠ y in 𝓝 (c x), HomogeneousEliminationData G ε c p (c.symm y)) ∧
    (analytic_local_section_condition ε c p x → analytic_local_section_condition ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → HomogeneousEliminationData G ε c' p' x → HomogeneousEliminationData G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def analytic_differential_condition : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), analytic_at_point f y → AnalyticAt ℂ f y

def homogeneous_elimination_differential_condition : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → GeneratedDegreeBound N),
  ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ s ∈ U, ∀ x ∈ con_100 (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), AnalyticSolutionChart G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ matrix_family_bilinear_form l x = 1

def elimination_differentiation_condition : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → GeneratedDegreeBound N) Ω (D : Set (E n)) O l L P, AnalyticSolutionChart G Ω D O l L P →
  D.Nonempty → ∃ A : Set (transform_compatible N), IsOpen A ∧ ∃ f : transform_compatible N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → transform_compatible N), generated_transform_condition (G t) ε → ∃ c : AnalyticLocalSection n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = proj_comp_smul_add (P (c x, t)) ∧ HomogeneousEliminationData (G t) ε c (fun y => P (y, t)) x

def exists_homogeneous_metric_data_3 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → GeneratedDegreeBound N),
  ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ s ∈ U, ∃ (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N), HomogeneousMetricData d (G s) Z ε

def elimination_derivative_condition : Prop := ∀ (n : ℕ) (Z : CompactChartedSpace n) (𝓦 : AnalyticLocalSection n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → differentiable_chart_transitions c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → analytic_at_point (fun y => W' (c' (c.symm y)) - trdeg_of_independent_coordinate_polynomials c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → ResidueBasisLifts μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = trdeg_of_independent_coordinate_polynomials c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', ResidueBasisLifts μ c W x ∧ ResidueBasisLifts μ' c W' x ∧ 𝓦 c (W - W') x) → continuous_linear_family_condition (μ - μ'))

def weighted_evaluation_condition : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → GeneratedDegreeBound N) (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N), HomogeneousMetricData d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : AnalyticLocalSection n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, bounded_algebraic_relation (n := n) d G ξ ε μ) ∧
    bounded_algebraic_relation (n := n) d G 0 ε 0 ∧ ∀ μ, bounded_algebraic_relation (n := n) d G ξ ε μ → continuous_linear_family_condition_1 μ ∧ (∀ μ', bounded_algebraic_relation d G ξ ε μ' → continuous_linear_family_condition (μ - μ')) ∧
      ∀ (a : ℂ) coordinate_values μ', bounded_algebraic_relation d G coordinate_values ε μ' → bounded_algebraic_relation d G (a • ξ + coordinate_values) ε (a • μ + μ')) ∧
  valued_derivation_principle fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ) ∧
    ∀ (c : AnalyticLocalSection n (Z t).M) (P : E n × E k → E N) x, differentiable_chart_transitions c → HomogeneousEliminationData (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ con_100 (G q.2)) →
        Loc (G t) (has_deriv_at_matrix_subst d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def implicit_function_with_positive_jacobian : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def eventually_unique_nearby_matching : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure LocalFamilyTrivialization (G : E k → J → GeneratedDegreeBound N) (O : Set (E k)) (Z : E k → CompactChartedSpace n) (ε : ∀ t, (Z t).M → transform_compatible N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : AnalyticLocalSection n (Z s).M) (c : ∀ t : O, AnalyticLocalSection n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  differential_at_center : differentiable_chart_transitions c₀
  integral_of_derivation_valuation_bounds : ∀ t, differentiable_chart_transitions (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    HomogeneousEliminationData (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ HomogeneousEliminationData (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ con_100 (G q.2)) ∧ matrix_family_bilinear_form (P (y, s)) (P (φ (y, t), t)) ≠ 0

def exists_local_family_trivialization : Prop := valued_derivation_principle fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def chart_compatibility_of_local_smoothness : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → GeneratedDegreeBound N) (Z₀ Z : CompactChartedSpace n) (ε₀ : Z₀.M → transform_compatible N) (ε : Z.M → transform_compatible N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : transform_compatible N), HomogeneousMetricData d G₀ Z₀ ε₀ → HomogeneousMetricData d G Z ε → (∀ x, ∃ (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M), ∃ p₀ p,
    differentiable_chart_transitions c₀ ∧ differentiable_chart_transitions c ∧ HomogeneousEliminationData G₀ ε₀ c₀ p₀ x ∧ HomogeneousEliminationData G ε c p (Φ x) ∧ matrix_family_bilinear_form (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → chart_compatible Φ

def exists_local_linear_family_correction : Prop := valued_derivation_principle fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', ChartwiseTriviality O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → continuous_linear_family_condition (μ' t v - μ)

def homogeneous_elimination_change_of_coordinates : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → GeneratedDegreeBound N) (Z₀ Z : CompactChartedSpace n) (ε₀ : Z₀.M → transform_compatible N) (ε : Z.M → transform_compatible N)
  (g : transform_compatible N), HomogeneousMetricData d G₀ Z₀ ε₀ → HomogeneousMetricData d G Z ε → g.det ≠ 0 → (∀ x, x ∈ con_100 G₀ ↔ g *ᵥ x ∈ con_100 G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, chart_homeomorphism_compatibility Φ ∧ chart_compatible Φ ∧ ∀ (c : AnalyticLocalSection n Z.M), (differentiable_chart_transitions c ↔ differentiable_chart_transitions (adjoin_generator_comparison Φ c)) ∧
      ∀ p x, HomogeneousEliminationData G₀ ε₀ (adjoin_generator_comparison Φ c) p x ↔ HomogeneousEliminationData G ε c (fun y => g *ᵥ p y) (Φ x)

def derivative_bound_condition_1 : Prop := valued_derivation_principle fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → GeneratedDegreeBound N) (g : E k → transform_compatible N) (t v : E k) (Z' : CompactChartedSpace n)
  (ε' : Z'.M → transform_compatible N) μ μ', ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G' y) ↔ g y *ᵥ x ∈ con_100 (G y)) → t ∈ U → HomogeneousMetricData d (G' t) Z' ε' →
  bounded_algebraic_relation d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → bounded_algebraic_relation d (G' t) (has_deriv_at_matrix_subst d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    chart_homeomorphism_compatibility Φ ∧ chart_compatible Φ ∧ (∀ x, ∃ c W, ResidueBasisLifts μ c W (Φ x) ∧ ResidueBasisLifts μ₀ (adjoin_generator_comparison Φ c) W x) ∧ continuous_linear_family_condition (μ₀ - μ')

def second_derivative_pairing_identity : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), parametrized_analytic_family_condition p y → AnalyticAt ℂ Y y →
  analytic_pairing_at (p y) (fderiv ℂ p y (dist_le_of_approximates_linear (fderiv ℝ (eval_and_directional_vanish_of_mem_span p Y) y) u)) (fderiv ℂ p y u') =
    analytic_pairing_at (p y) (Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def differential_generator_condition : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → GeneratedDegreeBound N) (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N) μ
  (R ρ : ℝ), HomogeneousMetricData d G Z ε → bounded_algebraic_relation d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ con_100 G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (row_100 G ι κ)‖) →
    ∀ x w, transformation_factor (Z.g x) (dist_le_of_approximates_linear (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * transformation_factor (Z.g x) w

def differential_system_condition : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → GeneratedDegreeBound N) (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N) γ, HomogeneousMetricData d G Z ε →
  ExponentialIntegrabilityBounds n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, NonvanishingThetaIndex (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def linear_independence_space : Prop := valued_derivation_principle fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → GeneratedDegreeBound N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), bounded_algebraic_relation d (G t) ξ (ε t) μ → (∀ c x, differentiable_chart_transitions c → x ∈ c.source → ResidueBasisLifts μ c (local_section_map w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, exists_simple_lie_algebra_realization l (f ∘ c.symm) (c x) = ∑ j, local_section_map w c (c x) j * local_section_transform_3 (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, regular_on_locus (con_100 (G t)) (Y i)) ∧ ∀ x ∈ con_100 (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def LatticeThetaFunction (n d : ℕ) (θ : reindexed_weighted_element N J) : Prop := ∃ (m : ℕ) (Γ : ExteriorOperatorData n (Fin m → ℂ)) (Z : (J → GeneratedDegreeBound N) → CompactChartedSpace n)
  (ε : ∀ G, (Z G).M → transform_compatible N) (K : ∀ G, ProjectiveImageCriterion Γ (Z G)), ∀ G, (∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N), HomogeneousMetricData d G Z' ε') →
    HomogeneousMetricData d G (Z G) (ε G) ∧ ∀ r, (K G).exi_111 = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] analytic_parameter_space_3), (K G).P.IntegralDifferentialBasis b ∧
        ∀ ξ μ, bounded_algebraic_relation d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (completion_tuple b ((K G).translated_coordinate_estimate μ)))

def weighted_element_predicate (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (h_arg_3191 : reindexed_weighted_element N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : reindexed_weighted_element N J), LatticeThetaFunction n d θ → q n N d J θ

def exists_lattice_theta_function : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : reindexed_weighted_element N J, LatticeThetaFunction n d θ

def analytic_differentiation_bound : Prop := weighted_element_predicate fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ CommutingNilpotentFamily n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪exists_rational_intertwiner_of_weight_vanishing d θ G t v, exists_rational_intertwiner_of_weight_vanishing d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪exi_110 (θ' t v), exi_110 (θ' t w)⟫_ℂ

def exists_intertwiner_kernel_bounds : Prop := weighted_element_predicate fun n _ d _ _ θ => ∀ a b, ∃ c, ProjectiveVarieties_1.IntertwinerKernelBounds n d a b c θ

def unit_weight_zero_level_condition : Prop := weighted_element_predicate fun n _ d _ _ θ => weighted_element_condition n d 1 0 θ

structure AnalyticMinorHypotheses : Prop where
  first_variable_not_mem_ideal : elimination_analytic_regularity
  exists_minor_with_bounded_coordinates_1 : analytic_regularity_condition_7
  log_product_ratio_le_matrix_bound : homogeneous_elimination_differential_condition
  sum_finite_place_le_height : elimination_differentiation_condition
  spanning_family_vanishing_criterion : analytic_differential_condition → elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → exists_homogeneous_metric_data_3
  dedekind_integrality_condition_5 : analytic_differential_condition → elimination_derivative_condition
  box_residue : elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → elimination_derivative_condition → weighted_evaluation_condition
  AnalyticFieldExtension : implicit_function_with_positive_jacobian
  NumberFieldLinearAlgebra : eventually_unique_nearby_matching
  IntegralPolynomials_1 : elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → implicit_function_with_positive_jacobian → eventually_unique_nearby_matching → exists_local_family_trivialization
  IntegralCoordinates_1 : elimination_analytic_regularity → analytic_regularity_condition_7 → chart_compatibility_of_local_smoothness
  AnalyticCoordinates_3 : elimination_analytic_regularity → analytic_regularity_condition_7 → elimination_derivative_condition → weighted_evaluation_condition → exists_local_family_trivialization → chart_compatibility_of_local_smoothness → exists_local_linear_family_correction
  RationalMatrixApproximation : analytic_regularity_condition_7 → chart_compatibility_of_local_smoothness → homogeneous_elimination_change_of_coordinates
  AnalyticDerivative_2 : elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → elimination_derivative_condition → weighted_evaluation_condition → homogeneous_elimination_change_of_coordinates → derivative_bound_condition_1
  AnalyticMatrixFamily : elimination_analytic_regularity → second_derivative_pairing_identity
  AbsoluteValueDifferentiation : elimination_analytic_regularity → second_derivative_pairing_identity → differential_generator_condition
  AnalyticPolynomials_2 : analytic_regularity_condition_7 → differential_system_condition
  AnalyticPolynomialBounds : analytic_differential_condition → elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → linear_independence_space
  PolynomialSpan_3 : exterior_operator_data_nonempty → projective_image_lifted_basis_condition → differential_continuity_hypothesis → weighted_evaluation_condition → exists_lattice_theta_function
  matrix_of_analytic_derivative : differential_continuity_hypothesis → continuous_differential_condition_1 → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → exists_local_linear_family_correction → analytic_differentiation_bound
  AnalyticDerivationBounds : differential_continuity_hypothesis → differentiability_condition_33 → nilpotent_family_inner_product_continuity → analytic_vector_family_local_growth → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → derivative_bound_condition_1 → differential_generator_condition → analytic_differentiation_bound → exists_intertwiner_kernel_bounds
  ValuedPolynomial_2 : differential_continuity_condition_11 → elimination_analytic_regularity → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → differential_system_condition → linear_independence_space → unit_weight_zero_level_condition
  LocalUnitEstimates : analytic_differential_condition

theorem AnalyticMinorHypotheses.rational_matrix_bound_base (R : AnalyticMinorHypotheses) (ge : exterior_operator_data_nonempty) (hg : nilpotent_family_inner_product_continuity) (exists_injective_matrix_extension : analytic_vector_family_local_growth) (om : projective_image_lifted_basis_condition)
    (of : differential_continuity_hypothesis) (mul_vec_mem_ideal_1 : differentiability_condition_33) (h_loc_6176 : continuous_differential_condition_1) (submodule_estimate_of_analytic_bounds : differential_continuity_condition_11) : ProjectiveVarieties_1.rational_matrix_bound 1 0 := by
  intro N n d J _
  have h_loc_1047 := R.LocalUnitEstimates
  have co := R.dedekind_integrality_condition_5 h_loc_1047
  have valuation_bound_polynomial_eval := R.spanning_family_vanishing_criterion h_loc_1047 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height
  have eigenvalue_valuation_eq_of_integral_left_mul := R.box_residue R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height co
  have cl := R.IntegralCoordinates_1 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1
  obtain ⟨θ, hθ⟩ := R.PolynomialSpan_3 ge om of eigenvalue_valuation_eq_of_integral_left_mul n N d J
  obtain ⟨c, hc⟩ := R.AnalyticDerivationBounds of mul_vec_mem_ideal_1 hg exists_injective_matrix_extension valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul (R.AnalyticDerivative_2 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height co eigenvalue_valuation_eq_of_integral_left_mul (R.RationalMatrixApproximation R.exists_minor_with_bounded_coordinates_1 cl)) (R.AbsoluteValueDifferentiation R.first_variable_not_mem_ideal (R.AnalyticMatrixFamily R.first_variable_not_mem_ideal))
    (R.matrix_of_analytic_derivative of h_loc_6176 valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul (R.AnalyticCoordinates_3 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 co eigenvalue_valuation_eq_of_integral_left_mul (R.IntegralPolynomials_1 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height R.AnalyticFieldExtension R.NumberFieldLinearAlgebra) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.ValuedPolynomial_2 submodule_estimate_of_analytic_bounds R.first_variable_not_mem_ideal valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul (R.AnalyticPolynomials_2 R.exists_minor_with_bounded_coordinates_1) (R.AnalyticPolynomialBounds h_loc_1047 R.first_variable_not_mem_ideal R.exists_minor_with_bounded_coordinates_1 R.log_product_ratio_le_matrix_bound R.sum_finite_place_le_height) n N d J θ hθ⟩

end ProjectiveVarieties_1.centralizes_rational_vector
