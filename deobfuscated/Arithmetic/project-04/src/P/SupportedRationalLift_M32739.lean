import P.NormKroneckerEqMul_M01082

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1 domain_condition)

def local_defect_integrable_and_integral_nonpos : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (φ : Y → ℝ)
  (τ : Space_1 n → ℝ) (α : Y → Space_1 n) (b : Y → ℂ), C.Num_100 → C.Smooth_1 φ → preserves_valuation_coloring C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.Closed_1 α → C.complex_coordinate_condition_2 (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => local_derivation_defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, local_derivation_defect τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def vanishing_of_independent_coordinate_tests : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → Space_1 n) (b : Y → ℂ), C.Num_100 → ContinuousOn ψ C.prime_quotient_substitution_relations → (∀ x ∈ C.prime_quotient_substitution_relations, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.complex_coordinate_condition_2 a b → MemLp v 2 C.μ → C.Closed_1 v → ∃ α : Y → Space_1 n, MemLp α 2 C.μ ∧ C.Closed_1 α ∧
    C.complex_coordinate_condition_2 (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, exists_bounded_radical_certificate (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, exists_bounded_radical_certificate (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, exi_114 (v x) (a x) ∂C.μ = ∫ x, exi_114 (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def tangent_coordinate_measure_condition : Prop := ∀ (n : ℕ) (τ ψ : Space_1 n → ℝ) (y v a : Space_1 n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ mem_weight_subgroup_of_block_diagonal ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - mem_weight_subgroup_of_block_diagonal τ y a - ‖complex_directional_term τ y a‖ ^ 2 / A →
    ‖exi_114 v a‖ ^ 2 ≤ F * (τ y * L - mem_weight_subgroup_of_block_diagonal τ y a - ‖complex_directional_term τ y a‖ ^ 2 / A) →
      2 * ‖exi_114 v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (local_derivation_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (mem_weight_subgroup_of_block_diagonal τ y a ≤ τ y * L + ε ^ 2 * exists_bounded_radical_certificate a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖exi_114 v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * local_derivation_defect τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (exists_bounded_radical_certificate a * Real.exp (-ψ y)) +
      ε * (exists_bounded_radical_certificate v * Real.exp (-f)))

def differentiable_map_condition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (φ F : Y → ℝ)
  (τ A : Space_1 n → ℝ) (v : Y → Space_1 n), C.Num_100 → domain_condition C.base → C.AnalyticPlurisubharmonicFunction φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.BlockNormalForm v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.prime_quotient_substitution_relations, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.norm_kronecker_eq_mul φ x a - mem_weight_subgroup_of_block_diagonal τ (C.p x) a - ‖complex_directional_term τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖exi_114 (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.norm_kronecker_eq_mul φ x a - mem_weight_subgroup_of_block_diagonal τ (C.p x) a - ‖complex_directional_term τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.Smooth_1 a → C.compact_chart_condition K a → ‖∫ x, exi_114 (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def exists_weighted_l2_derivative_solution : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (w : Y → ℝ)
  (v : Y → Space_1 n) (M : ℝ), C.Num_100 → ContinuousOn w C.prime_quotient_substitution_relations → (∀ x ∈ C.prime_quotient_substitution_relations, 0 < w x) → C.Smooth_1 v → 0 ≤ M →
  (∀ a K, C.Smooth_1 a → C.compact_chart_condition K a → ‖∫ x, exi_114 (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.exists_monic_division_degree_bound a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.evaluation_chart_condition O σ → directional_derivative_condition_1 O (u ∘ σ) (v ∘ σ)

def Regular_1 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (u : Y → ℂ)
  (v : Y → Space_1 n), C.Num_100 → C.BlockNormalForm v → (∀ O σ, C.evaluation_chart_condition O σ → directional_derivative_condition_1 O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.pair_decomposition_compatible_1 u' v ∧ u' =ᵐ[C.μ] u

def period_function_condition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (φ F : Y → ℝ)
  (s : Space_1 n → ℝ) (v : Y → Space_1 n), C.Num_100 → domain_condition C.base → C.AnalyticPlurisubharmonicFunction φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.BlockNormalForm v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.prime_quotient_substitution_relations, 0 ≤ F x ∧ ∀ a, 0 ≤ C.norm_kronecker_eq_mul φ x a + mem_weight_subgroup_of_block_diagonal s (C.p x) a ∧
    ‖exi_114 (v x) a‖ ^ 2 ≤ F x * (C.norm_kronecker_eq_mul φ x a + mem_weight_subgroup_of_block_diagonal s (C.p x) a)) → ∃ u, C.pair_decomposition_compatible_1 u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def differential_measure_condition_7 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y (n + 1))
  (a : Space_1 (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.Num_100 → ContinuousOn φ C.prime_quotient_substitution_relations → C.auxiliary_function_condition a f →
  ∃ (N : Set (Space_1 (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, exists_monic_annihilator_of_commute a z = 0 → z ∈ N) ∧
    (C.exists_algebraically_closed_lift N).DifferentiablePointGerm g ∧ (∀ x ∈ C.prime_quotient_substitution_relations, exists_monic_annihilator_of_commute a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {exists_map_of_aeval_eq_zero_iff a (Fin.tail z)}, wt f φ x

def SupportedRationalLift : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y (n + 1))
  (a : Space_1 (n + 1)) (g : Y → ℂ) (ε : ℝ), C.Num_100 → 0 < ε → (C.exists_algebraically_closed_lift (C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε})).DifferentiablePointGerm g →
  ∃ (G : Y → ℂ) (v : Y → Space_1 (n + 1)), C.BlockNormalForm v ∧ (∀ u, C.pair_decomposition_compatible_1 u v → C.DifferentiablePointGerm fun x => G x - exists_monic_annihilator_of_commute a (C.p x) * u x) ∧
    ∀ x ∈ C.prime_quotient_substitution_relations, ‖G x‖ ≤ ‖g x‖ ∧ (exists_monic_annihilator_of_commute a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖exists_monic_annihilator_of_commute a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖exi_114 (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * mem_weight_subgroup_of_block_diagonal (fun z => Real.log (ε ^ 2 + ‖exists_monic_annihilator_of_commute a z‖ ^ 2)) (C.p x) w

def exists_weighted_germ_extension : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.Num_100 → domain_condition C.base →
  C.AnalyticPlurisubharmonicFunction φ → 0 < ε → ε ≤ 1 → (C.exists_algebraically_closed_lift (C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε})).DifferentiablePointGerm g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.DifferentiablePointGerm F ∧ (∀ x ∈ C.prime_quotient_substitution_relations, exists_monic_annihilator_of_commute a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * M

def exists_weighted_germ_extension_on_preimage : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (B : Set (Space_1 (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.Num_100 →
  domain_condition B → IsCompact (closure B) → closure B ⊆ C.base → C.AnalyticPlurisubharmonicFunction φ → C.auxiliary_function_condition a f →
  C.auxiliary_weight a (wt f (φ + C.α)) ≤ M → ∃ F, (C.exists_algebraically_closed_lift B).DifferentiablePointGerm F ∧ (∀ x, C.p x ∈ B → exists_monic_annihilator_of_commute a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * M

def exists_subseq_tendsto_differentiable_germ : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n) (F : ℕ → Y → ℂ),
  C.Num_100 → (∀ x ∈ C.prime_quotient_substitution_relations, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.DifferentiablePointGerm G ∧ ∀ x ∈ C.prime_quotient_substitution_relations, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def directional_derivative_nonneg_criterion : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxiliaryPolynomialBounds Y n)
  (B : ℕ → Set (Space_1 n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.Num_100 → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.prime_quotient_substitution_relations) → Antitone φ → M < ⊤ →
  (∀ k, (C.exists_algebraically_closed_lift (B k)).DifferentiablePointGerm (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.DifferentiablePointGerm G ∧ (∀ x ∈ C.prime_quotient_substitution_relations, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def continuous_section_condition : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxiliaryPolynomialBounds Y (n + 1)) (a : Space_1 (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.Num_100 → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.AnalyticPlurisubharmonicFunction (φ k)) → Antitone φ → C.auxiliary_function_condition a f →
  (∀ k, C.auxiliary_weight a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.DifferentiablePointGerm F ∧ (∀ x ∈ C.prime_quotient_substitution_relations, exists_monic_annihilator_of_commute a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * M

def SchemeSetting_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.radial_contraction_condition → ∃ C : AuxiliaryPolynomialBounds U.Ω n, C.Num_100 ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.DifferentiablePointGerm f ↔ C.DifferentiablePointGerm fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.paired_integrals_eq_diagonal g = ∫⁻ x, g x ∂C.μ

def differentiable_section_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) [MeasurableSpace U.Ω]
  (C : AuxiliaryPolynomialBounds U.Ω (n + 1)) (a : Space_1 (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).DifferentiablePointGerm f → C.auxiliary_function_condition a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.auxiliary_weight a g ≤ (U.slice a).paired_integrals_eq_diagonal g'

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
