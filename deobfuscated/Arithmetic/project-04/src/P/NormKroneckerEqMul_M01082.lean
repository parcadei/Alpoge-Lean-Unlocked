import P.ExistsUniformTraceBound_M62212

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1 domain_condition)

structure AuxiliaryPolynomialBounds (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → Space_1 n
  sec : Y → Space_1 n → Y
  base : Set (Space_1 n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace AuxiliaryPolynomialBounds
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : AuxiliaryPolynomialBounds Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def prime_quotient_substitution_relations : Set Y := C.p ⁻¹' C.base

def exists_algebraically_closed_lift (B : Set (Space_1 n)) : AuxiliaryPolynomialBounds Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def Smooth_1 (f : Y → E) : Prop := ∀ x ∈ C.prime_quotient_substitution_relations, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def DifferentiablePointGerm (f : Y → ℂ) : Prop := ∀ x ∈ C.prime_quotient_substitution_relations, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def norm_kronecker_eq_mul (φ : Y → ℝ) (x : Y) (v : Space_1 n) : ℝ := mem_weight_subgroup_of_block_diagonal (φ ∘ C.sec x) (C.p x) v

def parabolic_conjugation_integrality (u : Y → ℂ) (x : Y) : Space_1 n := prime_factors_at_chart (u ∘ C.sec x) (C.p x)

def exists_monic_division_degree_bound (a : Y → Space_1 n) (x : Y) : ℂ := transformed_coordinate_value (a ∘ C.sec x) (C.p x)

def AnalyticPlurisubharmonicFunction (φ : Y → ℝ) : Prop := C.Smooth_1 φ ∧ ∀ x ∈ C.prime_quotient_substitution_relations, ∀ v, 0 ≤ C.norm_kronecker_eq_mul φ x v

def BlockNormalForm (v : Y → Space_1 n) : Prop := ∀ x ∈ C.prime_quotient_substitution_relations, ∃ g : Space_1 n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ prime_factors_at_chart g ξ = v (C.sec x ξ)

def pair_decomposition_compatible_1 (u : Y → ℂ) (v : Y → Space_1 n) : Prop := C.Smooth_1 u ∧ ∀ x ∈ C.prime_quotient_substitution_relations, C.parabolic_conjugation_integrality u x = v x

def compact_chart_condition (K : Set (Space_1 n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.prime_quotient_substitution_relations, C.p x ∉ K → f x = 0

def lift (O : Set (Space_1 n)) (σ : Space_1 n → Y) (θ : Space_1 n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + exists_bounded_radical_certificate (C.p x))

def auxiliary_weight (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a η}, g x

variable [TopologicalSpace Y]

def evaluation_chart_condition (O : Set (Space_1 n)) (σ : Space_1 n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def finite_lattice_configuration (O : Set (Space_1 n)) {d : ℕ} (σ : Fin d → Space_1 n → Y) : Prop :=
  (∀ i, C.evaluation_chart_condition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure Num_100 : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.prime_quotient_substitution_relations, (∃ O, C.evaluation_chart_condition O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → Space_1 n → Y), C.finite_lattice_configuration O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def Closed_1 (v : Y → Space_1 n) : Prop := ∀ O σ, C.evaluation_chart_condition O σ → chart_coefficient_condition O (v ∘ σ) 0

def complex_coordinate_condition_2 (a : Y → Space_1 n) (b : Y → ℂ) : Prop := ∀ O σ, C.evaluation_chart_condition O σ → local_differential_condition O (a ∘ σ) (b ∘ σ)

def auxiliary_function_condition (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.evaluation_chart_condition O σ → DifferentiableOn ℂ (fun η => f (σ (exists_map_of_aeval_eq_zero_iff a η))) (exists_map_of_aeval_eq_zero_iff a ⁻¹' O)

structure LocalSectionAxioms : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.exists_algebraically_closed_lift B).Num_100
  sec_proj_eq_self : ∀ x ∈ C.prime_quotient_substitution_relations, C.sec x (C.p x) = x
  eventually_section_compatible : ∀ x ∈ C.prime_quotient_substitution_relations, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.prime_quotient_substitution_relations ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  analytic_family_specialization_1 : ∀ O σ, C.evaluation_chart_condition O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.evaluation_chart_condition O σ → C.evaluation_chart_condition O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.Smooth_1 f →
    ContinuousOn f C.prime_quotient_substitution_relations ∧ ∀ O σ, C.evaluation_chart_condition O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : Space_1 n → E), ∀ x ∈ C.prime_quotient_substitution_relations, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  integral_of_derivation_valuation_bounds : ∀ f, C.DifferentiablePointGerm f → C.Smooth_1 f ∧ (∀ x ∈ C.prime_quotient_substitution_relations, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.evaluation_chart_condition O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space_1 n)) (σ : Space_1 n → Y) (θ : Space_1 n → E),
    C.evaluation_chart_condition O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.Smooth_1 (C.lift O σ θ) ∧ C.compact_chart_condition (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.prime_quotient_substitution_relations,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure FiberCountingMeasure : Prop where
  ae_mem_relations : ∀ᵐ x ∂C.μ, x ∈ C.prime_quotient_substitution_relations
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.prime_quotient_substitution_relations → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → Space_1 n → Y), IsOpen O → C.finite_lattice_configuration O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  ae_and_lintegral_image_chart : ∀ O σ, C.evaluation_chart_condition O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  analytic_family_specialization_1 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space_1 n)) (σ : Space_1 n → Y) (g : Y → E),
    C.evaluation_chart_condition O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.prime_quotient_substitution_relations → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.compact_chart_condition K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.exists_algebraically_closed_lift W).μ

structure DifferentialExactness : Prop where
  exact : ∀ v, C.BlockNormalForm v → C.Smooth_1 v ∧ C.Closed_1 v
  parabolic_conjugation_integrality : ∀ u, C.Smooth_1 u → C.BlockNormalForm (C.parabolic_conjugation_integrality u) ∧ ∀ K, C.compact_chart_condition K u → C.compact_chart_condition K (C.parabolic_conjugation_integrality u)
  exists_monic_division_degree_bound : ∀ a, C.Smooth_1 a → C.Smooth_1 (C.exists_monic_division_degree_bound a) ∧ C.complex_coordinate_condition_2 a (C.exists_monic_division_degree_bound a) ∧ ∀ K, C.compact_chart_condition K a → C.compact_chart_condition K (C.exists_monic_division_degree_bound a)
  linear : ∀ (a a' : Y → Space_1 n) (c : ℂ), C.Smooth_1 a → C.Smooth_1 a' → C.Smooth_1 (a + a') ∧ C.Smooth_1 (c • a) ∧
    ∀ x ∈ C.prime_quotient_substitution_relations, C.exists_monic_division_degree_bound (a + a') x = C.exists_monic_division_degree_bound a x + C.exists_monic_division_degree_bound a' x ∧ C.exists_monic_division_degree_bound (c • a) x = c * C.exists_monic_division_degree_bound a x
  norm_kronecker_eq_mul : ∀ (φ : Y → ℝ) (κ : Space_1 n → ℝ), C.Smooth_1 φ → ContDiffOn ℝ ∞ κ C.base → C.Smooth_1 (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.prime_quotient_substitution_relations, ∀ v, C.norm_kronecker_eq_mul (fun x => φ x + κ (C.p x)) x v = C.norm_kronecker_eq_mul φ x v + mem_weight_subgroup_of_block_diagonal κ (C.p x) v

end AuxiliaryPolynomialBounds

def box_parametrization_principle (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, AuxiliaryPolynomialBounds Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n), C.Num_100 → P C

def local_section_box_parametrization : Prop := box_parametrization_principle AuxiliaryPolynomialBounds.LocalSectionAxioms

def fiber_counting_box_parametrization : Prop := box_parametrization_principle AuxiliaryPolynomialBounds.FiberCountingMeasure

def DifferentialExactnessHypotheses : Prop := box_parametrization_principle AuxiliaryPolynomialBounds.DifferentialExactness

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
