import P.BoundedLatticePairsOfMem_M20449
import P.ExistsColumnChoiceForDetProduct_M91874
import P.AnalyticLocalSection_M94713

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
open SmoothHypersurfaces_1.centralizes_rational_vector

variable {n m r N : ℕ}

def flat_bound_of_surjective_tests (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def weighted_sum_on_count_fibre (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def analytic_section_compatibility_1 {X : CompactChartedSpace n} {Y : CompactChartedSpace (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → AnalyticLocalSection n X.M) (c' : AnalyticLocalSection (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = flat_bound_of_surjective_tests fun i => c i (π y i)

structure ProductChartCompatibility (X : CompactChartedSpace n) (Y : CompactChartedSpace (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  chart_at_center_eq_self : ∀ y, analytic_section_compatibility_1 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, transformation_factor (Y.g y) w = ∑ i, transformation_factor (X.g (π y i)) (weighted_sum_on_count_fibre w i)

def exists_summable_local_majorant {Z : CompactChartedSpace m} {X : CompactChartedSpace n} (ψ : Z.M → X.M) (c : AnalyticLocalSection m Z.M) (c' : AnalyticLocalSection n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def chart_family_condition {Z : CompactChartedSpace (r * n)} {X : CompactChartedSpace n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : AnalyticLocalSection (r * n) Z.M) (c' : Fin r → AnalyticLocalSection n X.M) (f : E (r * n) → ℂ), differentiable_chart_transitions c ∧ z ∈ c.source ∧ analytic_at_point f (c z) ∧
    (∀ i, differentiable_chart_transitions (c' i) ∧ ψ i z ∈ (c' i).source ∧ analytic_at_point (exists_summable_local_majorant (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), local_section_value_1 Ω c y = f y * (exists_section_derivative_matrix (fderiv ℝ (fun y => flat_bound_of_surjective_tests fun i => exists_summable_local_majorant (ψ i) c (c' i) y) y)).det

def chart_differential_compatibility {Z : CompactChartedSpace m} {X : CompactChartedSpace n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  continuous_linear_family_condition_1 ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, ResidueBasisLifts μ c W z ∧ ∀ i, ∃ c' W', ResidueBasisLifts ν c' W' (ψ i z) ∧
    analytic_at_point (fun y => section_linearization c' (exists_summable_local_majorant (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (exists_summable_local_majorant (ψ i) c c') y (W y) +
      W' (exists_summable_local_majorant (ψ i) c c' y)) (c z)

def chart_transform_condition (Z : CompactChartedSpace n) (g : Z.M → transform_compatible n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, differentiable_chart_transitions c ∧ x ∈ c.source ∧ local_matrix_coordinate_condition (local_section_transform_3 g c) θ (c x)
abbrev CompactChartedSpace.chain_of_injective_reindexing (Z : CompactChartedSpace n) (g : Z.M → transform_compatible n) (h : chart_transform_condition Z g) : CompactChartedSpace n := { Z with g := g, pos := h.1, wedge_derivative_formula := h.2 }

def compatible_chart_transform {Z₀ Z : CompactChartedSpace n} (g₀ : Z₀.M → transform_compatible n) (g : Z.M → transform_compatible n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c₀ → differentiable_chart_transitions c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (measure_parameter θ : E n → Fin n → ℂ) (ψ : E n → ℂ), local_matrix_coordinate_condition (local_section_transform_3 g₀ c₀) measure_parameter (c₀ x) ∧ local_matrix_coordinate_condition (local_section_transform_3 g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ local_section_differential_1 η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (derivation_eq_on_transcendence_basis j ∘L trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) y) - ∑ j, measure_parameter y j • derivation_eq_on_transcendence_basis j + fderiv ℝ ψ y

def local_section_compatibility {Z : CompactChartedSpace n} (e : Z.M → transform_compatible N) (c : AnalyticLocalSection n Z.M) (q : E n → E N) (x : Z.M) : Prop := differentiable_chart_transitions c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ proj_comp_smul_add (q y) = e (c.symm y)
def chart_coordinate_compatibility {Z : CompactChartedSpace n} (e : Z.M → transform_compatible N) (γ : Z.M → transform_compatible n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → x ∈ c.source → ∃ q, local_section_compatibility e c q x) ∧
  ∀ c q x, local_section_compatibility e c q x → local_section_transform_3 γ c =ᶠ[𝓝 (c x)] exists_local_analytic_test q ∧ local_matrix_coordinate_condition (local_section_transform_3 γ c) (wedge_derivative_formula q) (c x)

def ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => completion_tuple b (K.translated_coordinate_estimate μ)).prod *ᵥ co b (K.top Ω)

def analytic_extension_hypothesis_1 : Prop := ∀ (n r : ℕ) (X : CompactChartedSpace n), ∃ (Y : CompactChartedSpace (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), ProductChartCompatibility X Y π
def analytic_continuity_condition_8 : Prop := ∀ (n r : ℕ) (X : CompactChartedSpace n) (Y : CompactChartedSpace (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), ProductChartCompatibility X Y π →
  (∀ c : Fin r → AnalyticLocalSection n X.M, (∃ c', analytic_section_compatibility_1 π c c') ∧ ∀ c', analytic_section_compatibility_1 π c c' → (∀ i, differentiable_chart_transitions (c i)) → differentiable_chart_transitions c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = flat_bound_of_surjective_tests (fun i => toP (c i) (c i (π y i)) (weighted_sum_on_count_fibre w i)) ∧
      section_linearization c' (c' y) w = flat_bound_of_surjective_tests fun i => section_linearization (c i) (c i (π y i)) (weighted_sum_on_count_fibre w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → AnalyticLocalSection n X.M) c' (W : Fin r → E n → E n) y, analytic_section_compatibility_1 π c c' → (∀ i, ResidueBasisLifts ν (c i) (W i) (π y i)) →
      ResidueBasisLifts ν' c' (fun z => flat_bound_of_surjective_tests fun i => W i (weighted_sum_on_count_fibre z i)) y) ∧
    ∀ a : ℝ, (∀ x w, transformation_factor (X.g x) (dist_le_of_approximates_linear (ν x) w) ≤ a ^ 2 * transformation_factor (X.g x) w) →
      ∀ y w, transformation_factor (Y.g y) (dist_le_of_approximates_linear (ν' y) w) ≤ a ^ 2 * transformation_factor (Y.g y) w

def analytic_growth_condition_1 : Prop := ∀ (n : ℕ) (Z X : CompactChartedSpace n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ analytic_at_point (exists_column_choice_for_det_product ψ c c') (c z) ∧ analytic_at_point f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), local_section_value_1 Ω c y = f y * (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ c c') y)).det) →
    ∃ F, DifferentialPointConfiguration ψ F ∧ Ω = fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det

def local_matrix_coordinates_pullback : Prop := ∀ (n : ℕ) (g : E n → transform_compatible n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), analytic_at_point τ y₀ →
  local_matrix_coordinate_condition g θ (τ y₀) → local_matrix_coordinate_condition (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* exists_section_derivative_matrix (fderiv ℝ τ y)) y₀
def analytic_comparison_condition : Prop := ∀ (n : ℕ) (Z X : CompactChartedSpace n) (ψ : Z.M → X.M) (F : Z.M → ℂ), DifferentialPointConfiguration ψ F →
  (∀ ε > (0 : ℝ), chart_transform_condition Z fun z => pull (map_prod_det ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (map_prod_det ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def interval_filtration_condition : Prop := compact_chart_comparison fun n _ _ _ _ G Z K => ∀ (g : Z.M → transform_compatible n) (h : chart_transform_condition Z g) (K' : ProjectiveImageCriterion G (Z.chain_of_injective_reindexing g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.chain_of_injective_reindexing g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.IntegralDifferentialBasis b → K'.P.IntegralDifferentialBasis b' → NonvanishingThetaIndex (n := n) Ω → (∀ μ ∈ l, continuous_linear_family_condition_1 μ ∧ DifferentialHeightData (completion_tuple b K.P.T) (completion_tuple b (K.translated_coordinate_estimate μ)) (-2)) →
      exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b l Ω) ≤ exists_bounded_radical_certificate (K'.exists_multiple_of_eigenvalue_mem b' l Ω)

def analytic_domain_condition_2 : Prop := exterior_operator_principle fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : CompactChartedSpace n) (K : ProjectiveImageCriterion G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    DifferentialPointConfiguration ψ F → K.P.IntegralDifferentialBasis b → (∀ q ∈ l, ideal_pair_compatibility ψ q.1 q.2 ∧ DifferentialHeightData (completion_tuple b K.P.T) (completion_tuple b (K.translated_coordinate_estimate q.1)) (-2) ∧
      ∀ x w, transformation_factor (X.g x) (dist_le_of_approximates_linear (q.2 x) w) ≤ a ^ 2 * transformation_factor (X.g x) w) →
      exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b (l.map Prod.fst) fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b [] fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det)
def analytic_parameter_condition_2 : Prop := ∀ (n r m : ℕ) (G : ExteriorOperatorData (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : CompactChartedSpace (r * n)) (X : CompactChartedSpace n)
  (K : ProjectiveImageCriterion G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), chart_family_condition ψ Ω → K.P.IntegralDifferentialBasis b →
    (∀ i, chart_differential_compatibility ψ (μ i) (ν i) ∧ DifferentialHeightData (completion_tuple b K.P.T) (completion_tuple b (K.translated_coordinate_estimate (μ i))) (-2) ∧
      ∀ x w, transformation_factor (X.g x) (dist_le_of_approximates_linear (ν i x) w) ≤ a ^ 2 * transformation_factor (X.g x) w) →
      exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b [] Ω)

def chart_transport_det_integral_eq : Prop := projective_chart_transport_principle fun n _ _ _ _ _ Z₀ Z K₀ K Φ => chart_compatible Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → transform_compatible n) (γ : Fin r → Z.M → transform_compatible n),
  (∀ i, compatible_chart_transform (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def exists_chart_coordinates_of_local_sections : Prop := ∀ (n N : ℕ) (Z : CompactChartedSpace n) (e : Z.M → transform_compatible N), (∀ x, ∃ c q, local_section_compatibility e c q x) → ∃ γ, chart_coordinate_compatibility e γ
def compatible_chart_transform_of_trace_ne_zero : Prop := ∀ (n N : ℕ) (Z₀ Z : CompactChartedSpace n) (e₀ : Z₀.M → transform_compatible N) (e : Z.M → transform_compatible N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  chart_coordinate_compatibility e₀ γ₀ → chart_coordinate_compatibility e γ → chart_homeomorphism_compatible Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → compatible_chart_transform γ₀ γ Φ

def lifted_basis_differential_height_condition : Prop := exterior_operator_principle fun n _ _ _ _ G => ∀ Z₀ : CompactChartedSpace n, finite_dimensional_space_principle fun B _ _ _ => ∀ (O : Set B) (Z : B → CompactChartedSpace n) Φ μ 𝓢,
  ChartwiseTriviality O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : ProjectiveImageCriterion G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.IntegralDifferentialBasis b → ∀ v,
    DifferentialHeightData (completion_tuple b K.P.T) (completion_tuple b (K.translated_coordinate_estimate (μ t v))) (-2)
def directional_certificate_growth_condition : Prop := finite_dimensional_matrix_predicate fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  local_growth_condition (fun t => exists_bounded_radical_certificate (x (s + t • w))) 0 (-(exists_bounded_radical_certificate (θ s w *ᵥ x s) / exists_bounded_radical_certificate (x s)))

def continuous_real_det_ratio : Prop := ∀ (n : ℕ) (Z : CompactChartedSpace n) (γ : Z.M → transform_compatible n),
  (∀ x, ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ x ∈ c.source ∧ ContinuousAt (local_section_transform_3 γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def analytic_at_of_tangent_span : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), parametrized_analytic_family_condition p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, proj_comp_smul_add (q z) = proj_comp_smul_add (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => eval_and_directional_vanish_of_mem_span p (fun _ => q z) (τ z)) y)

def chart_integral_le_tsum_lintegral : Prop := compact_chart_comparison fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, NonvanishingThetaIndex (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, local_section_value_1 Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def cone_linearization_iff_exists_derivable_curve : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → GeneratedDegreeBound N),
  ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G → ∀ y ∈ U, ∀ x ∈ con_100 (G y), ∀ v ν, (∀ j, bounded_relation_complexity_comp (G y) x ν j + eval x (has_deriv_at_matrix_subst d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ con_100 (G (y + t • v))

def analytic_section_differentiability_condition : Prop := ∀ (N : ℕ) (J : Type) (G : J → GeneratedDegreeBound N) (x : E N), (power_series_evaluation_condition (gen G) (RingHom.id ℂ) x ↔ x ∈ con_100 G) ∧
  (x ∈ con_100 G → ∀ w, w ∈ ProjectiveVarieties_1.tangent_1 (gen G) (RingHom.id ℂ) x ↔ bounded_relation_complexity_comp G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → proj_comp_smul_add (a • x) = proj_comp_smul_add x) ∧
  (x ≠ 0 → ContinuousAt proj_comp_smul_add x ∧ matrix_family_bilinear_form x x ≠ 0 ∧ ∀ z, z ≠ 0 → (proj_comp_smul_add x = proj_comp_smul_add z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (proj_comp_smul_add x * proj_comp_smul_add z) ≠ 0 ↔ matrix_family_bilinear_form x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ con_100 G → bounded_relation_complexity_comp G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ con_100 G ∧ ∀ w, bounded_relation_complexity_comp G (a • x) w = 0 ↔ bounded_relation_complexity_comp G x w = 0

def det_norm_sq_le_pairing_det_bound : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => analytic_pairing_at (x i) (A i a) (A i b)).det.re

def charted_deformation_of_local_trivializations : Prop := valued_derivation_principle fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P → ChartedDeformationData O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, chart_compatible (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → continuous_linear_family_condition (μ' t v - μ)

structure AnalyticContinuityHypotheses : Prop extends AnalyticLatticeHypotheses where
  (ComplexMatrix_1 : analytic_parameter_condition_2) (SmoothMaps : chart_transport_det_integral_eq) (AnalyticMatrices : exists_chart_coordinates_of_local_sections) (AnalyticParametrization_1 : compatible_chart_transform_of_trace_ne_zero) (matrix_continuity_1 : lifted_basis_differential_height_condition) (finite_analytic_law : directional_certificate_growth_condition) (ContinuousMatrixMaps_2 : continuous_real_det_ratio)
  (AnalyticContinuity_4 : analytic_at_of_tangent_span) (DifferentialNormBounds : chart_integral_le_tsum_lintegral) (PolynomialDerivative_1 : cone_linearization_iff_exists_derivable_curve) (PolynomialReduction_3 : analytic_section_differentiability_condition) (ComplexMatrixSubspaces : det_norm_sq_le_pairing_det_bound) (matrix_filter_condition_1 : charted_deformation_of_local_trivializations) (DedekindArithmetic_10 : local_family_trivialization_exists)

structure GaloisDisplacementHypotheses : Prop where
  has_maximal_galois_displacement : DifferentialHypotheses → analytic_extension_hypothesis_1
  weighted_value_condition : DifferentialHypotheses → analytic_continuity_condition_8
  galois_extension_condition_3 : DifferentialHypotheses → analytic_differential_condition → analytic_growth_condition_1
  CoordinateDifferentiation : AnalyticHypotheses → local_matrix_coordinates_pullback
  ContinuousDerivatives_1 : DifferentialHypotheses → continuous_measure_hypothesis_1 → local_matrix_coordinates_pullback → continuous_real_det_ratio → analytic_comparison_condition
  IntegralSpecialization_1 : ExtendedDifferentialHypotheses → continuous_real_det_ratio → interval_filtration_condition
  RecursiveMeasure : ExtendedDifferentialHypotheses → continuous_measure_hypothesis_1 → product_measure_condition → analytic_comparison_condition → interval_filtration_condition → analytic_domain_condition_2
  ComplexMatrix_1 : DifferentialHypotheses → continuous_measure_hypothesis_1 → analytic_extension_hypothesis_1 → analytic_continuity_condition_8 → analytic_growth_condition_1 → analytic_domain_condition_2 → analytic_parameter_condition_2
  SmoothMaps : ExtendedDifferentialHypotheses → coordinate_product_condition → interval_filtration_condition → continuous_real_det_ratio → chart_transport_det_integral_eq
  AnalyticMatrices : AnalyticLatticeHypotheses → analytic_section_differentiability_condition → exists_chart_coordinates_of_local_sections
  AnalyticParametrization_1 : AnalyticLatticeHypotheses → analytic_section_differentiability_condition → compatible_chart_transform_of_trace_ne_zero
  matrix_continuity_1 : ExtendedDifferentialHypotheses → differential_regularity_condition → differential_extension_condition_4 → continuous_differential_condition_1 → lifted_basis_differential_height_condition
  finite_analytic_law : exists_spanning_family_with_det_norm_sq → local_reduction_derivative_condition → directional_certificate_growth_condition
  ContinuousMatrixMaps_2 : DifferentialHypotheses → continuous_real_det_ratio
  AnalyticContinuity_4 : elimination_analytic_regularity → analytic_section_differentiability_condition → analytic_at_of_tangent_span
  DifferentialNormBounds : DifferentialHypotheses → chart_integral_le_tsum_lintegral
  PolynomialDerivative_1 : homogeneous_elimination_differential_condition → analytic_section_differentiability_condition → cone_linearization_iff_exists_derivable_curve
  PolynomialReduction_3 : analytic_section_differentiability_condition
  ComplexMatrixSubspaces : exists_spanning_family_with_det_norm_sq → det_norm_sq_le_pairing_det_bound
  matrix_filter_condition_1 : AnalyticLatticeHypotheses → charted_deformation_of_local_trivializations

theorem GaloisDisplacementHypotheses.differential_elimination_bound (R : GaloisDisplacementHypotheses) (o : AnalyticLatticeHypotheses) (option_equiv_left_rename_some : continuous_measure_hypothesis_1) (ol : product_measure_condition) (exists_invariant_of_bounded_degree : coordinate_product_condition) (com_124 : differential_regularity_condition)
    (dyadic_quadratic_valuation_bound : differential_extension_condition_4) (derivative_transformed_section : local_reduction_derivative_condition) (bifiltration_and_deriv_compatibility_of_over : local_family_trivialization_exists) : AnalyticContinuityHypotheses :=
  have h : ExtendedDifferentialHypotheses := o.toLatticeSpanningWitness.toExtendedDifferentialHypotheses
  have c : DifferentialHypotheses := h.toDifferentialHypotheses
  have h_loc_17551 := R.ContinuousMatrixMaps_2 c
  have definable_determinant_product_equations := R.IntegralSpecialization_1 h h_loc_17551
  ⟨o, R.ComplexMatrix_1 c option_equiv_left_rename_some (R.has_maximal_galois_displacement c) (R.weighted_value_condition c) (R.galois_extension_condition_3 c o.LocalUnitEstimates) (R.RecursiveMeasure h option_equiv_left_rename_some ol (R.ContinuousDerivatives_1 c option_equiv_left_rename_some (R.CoordinateDifferentiation c.toAnalyticHypotheses) h_loc_17551) definable_determinant_product_equations), R.SmoothMaps h exists_invariant_of_bounded_degree definable_determinant_product_equations h_loc_17551,
    R.AnalyticMatrices o R.PolynomialReduction_3, R.AnalyticParametrization_1 o R.PolynomialReduction_3, R.matrix_continuity_1 h com_124 dyadic_quadratic_valuation_bound o.SmoothCoordinates, R.finite_analytic_law o.FreeGradedGenerators derivative_transformed_section, h_loc_17551, R.AnalyticContinuity_4 o.first_variable_not_mem_ideal R.PolynomialReduction_3, R.DifferentialNormBounds c, R.PolynomialDerivative_1 o.log_product_ratio_le_matrix_bound R.PolynomialReduction_3,
    R.PolynomialReduction_3, R.ComplexMatrixSubspaces o.FreeGradedGenerators, R.matrix_filter_condition_1 o, bifiltration_and_deriv_compatibility_of_over⟩

end ProjectiveVarieties_1.centralizes_rational_vector
