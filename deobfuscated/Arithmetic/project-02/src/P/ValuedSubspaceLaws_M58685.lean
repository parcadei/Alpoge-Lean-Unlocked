import P.EffectiveForm_M40759

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def extend_family_off_zero_locus : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.exists_nearby_value_with_bounded_finset ξ).ncard = U.finrank_adjoin_le_card_of_galois_labels) ∧
  (∀ O : Set (Space_1 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 n → X, (∀ i, U.evaluation_chart_condition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.exists_nearby_value_with_bounded_finset ξ)) ∧
  (∀ O σ, U.evaluation_chart_condition O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.DifferentiablePointGerm f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.evaluation_chart_condition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.DifferentiablePointGerm f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.DifferentiablePointGerm f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, BoundaryClosedFlags.radial_contraction_and_connected ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def meromorphic_differential_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x) ∧ U.paired_integrals_eq_diagonal g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.exists_polynomial_of_independent_ratios w) : Set (X → ℂ)) = U.exists_polynomial_of_independent_ratios w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.derivation_coordinate_valuation φ) : Set (X → ℂ)) = U.derivation_coordinate_valuation φ) ∧
  U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def padic_subfield_polynomial_continuity : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BoundaryClosedFlags X n)
  (π : X' → X) (d : ℕ), U.radial_contraction_condition → U.Isc_100 π d → (U.pull π).radial_contraction_condition ∧ (U.pull π).finrank_adjoin_le_card_of_galois_labels = d * U.finrank_adjoin_le_card_of_galois_labels ∧
  (∀ f, U.DifferentiablePointGerm f → (U.pull π).DifferentiablePointGerm (f ∘ π)) ∧ (∀ f, U.is_differentiable_function f → (U.pull π).is_differentiable_function (f ∘ π)) ∧
  (∀ B, U.SeparatedBasisData B → (U.pull π).SeparatedBasisData (B ∘ π)) ∧ (∀ φ, U.IsMeromorphicUnitAtCusp φ → (U.pull π).IsMeromorphicUnitAtCusp (φ ∘ π)) ∧
  (∀ f, (U.pull π).DifferentiablePointGerm f → U.DifferentiablePointGerm fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.has_unit_multiplier V J → (∀ f, (U.pull π).is_differentiable_function f → (V.pull π).is_differentiable_function f) →
    (U.pull π).has_unit_multiplier (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).Isc_100 ϖ e → U.Isc_100 (π ∘ ϖ) (e * d)

def valued_field_extension_condition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_condition →
  (∀ᵐ a : Space_1 (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).radial_contraction_condition ∧ (U.slice a).finrank_adjoin_le_card_of_galois_labels = U.finrank_adjoin_le_card_of_galois_labels ∧
    (∀ f, U.DifferentiablePointGerm f → (U.slice a).DifferentiablePointGerm f) ∧ (∀ f, U.is_differentiable_function f → (U.slice a).is_differentiable_function f) ∧
    (∀ B, U.SeparatedBasisData B → (U.slice a).SeparatedBasisData B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def meromorphic_derivative_condition : Prop := ∀ n : ℕ, (exists_finite_coordinates_of_rel_prime n).NeBot ∧ (∀ᶠ L in exists_finite_coordinates_of_rel_prime n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (Space_1 (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in exists_finite_coordinates_of_rel_prime n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : BoundaryClosedFlags X 1), C.exists_branched_fibers_and_pullback (0, 1) = C) ∧
  (∀ (X : Type) (U : BoundaryClosedFlags X (n + 2)) (a : Space_1 (n + 2)) (L : Space_1 (n + 1) × Space_1 (n + 1)), (U.slice a).exists_branched_fibers_and_pullback L =
    U.exists_branched_fibers_and_pullback (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_condition → ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
    (U.exists_branched_fibers_and_pullback L).radial_contraction_condition ∧ (U.exists_branched_fibers_and_pullback L).finrank_adjoin_le_card_of_galois_labels = U.finrank_adjoin_le_card_of_galois_labels ∧ (∀ f, U.DifferentiablePointGerm f → (U.exists_branched_fibers_and_pullback L).DifferentiablePointGerm f) ∧
    (∀ f, U.is_differentiable_function f → (U.exists_branched_fibers_and_pullback L).is_differentiable_function f) ∧ (∀ B, U.SeparatedBasisData B → (U.exists_branched_fibers_and_pullback L).SeparatedBasisData B) ∧
    (∀ φ, U.IsMeromorphicUnitAtCusp φ → (U.exists_branched_fibers_and_pullback L).IsMeromorphicUnitAtCusp φ) ∧ (U.exists_branched_fibers_and_pullback L).Le U.α (U.exists_branched_fibers_and_pullback L).α ∧ (U.exists_branched_fibers_and_pullback L).Le (U.exists_branched_fibers_and_pullback L).α U.α

def meromorphic_extension_condition_2 : Prop := ∀ (n : ℕ) (O : Set (Space_1 n)) (h f : Space_1 n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def meromorphic_differential_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.is_differentiable_function fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.is_differentiable_function f → U.is_differentiable_function g → U.is_differentiable_function (f + g) ∧ U.is_differentiable_function (f * g)) ∧
  (∀ f g, U.is_differentiable_function f → EqOn f g U.Ω → U.is_differentiable_function g) ∧
  (∀ f, U.is_differentiable_function f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.is_differentiable_function f → (∀ x ∈ U.Ω, f x ≠ 0) → U.is_differentiable_function f⁻¹) ∧
  U.SeparatedBasisData 0 ∧ U.SeparatedBasisData U.α ∧ (∀ B B', U.SeparatedBasisData B → U.SeparatedBasisData B' → U.SeparatedBasisData (B + B')) ∧
  ∀ φ, U.IsMeromorphicUnitAtCusp φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def fiber_sum_growth_of_closed_ball_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (h_loc_13854 : Space_1 n) (r b : ℝ), U.radial_contraction_condition → (∀ i, f i ∈ U.derivation_coordinate_valuation ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall h_loc_13854 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, sq_le_sum_norm_pow_sq f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, sq_le_sum_norm_pow_sq f x ≤ b * max 1 (‖ξ - h_loc_13854‖ / r) ^ (2 * m)

def analytic_measure_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.radial_contraction_condition → (∀ i, U.IsMeromorphicUnitAtCusp (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.exists_spanning_families_of_power_bound φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.derivation_coordinate_valuation (φ + (c : ℝ) • U.α)

def kernel_local_power_decay : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Submodule ℂ (X → ℂ))
  (ξ : Space_1 n), U.radial_contraction_condition → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.DifferentiablePointGerm f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.finrank_adjoin_le_card_of_galois_labels * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.exists_nearby_value_with_bounded_finset ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def meromorphic_derivative_condition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  (∀ m : ℕ, dim (U.derivation_coordinate_valuation ((m : ℝ) • U.α)) ≤ U.finrank_adjoin_le_card_of_galois_labels * (m + n).choose n) ∧ ∀ φ, U.IsMeromorphicUnitAtCusp φ →
    Module.Finite ℂ (Submodule.span ℂ (U.exists_spanning_families_of_power_bound φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.derivation_coordinate_valuation φ)) ∧
    (∀ f ∈ U.exists_spanning_families_of_power_bound φ ∪ U.derivation_coordinate_valuation φ, U.is_differentiable_function f) ∧ U.derivation_coordinate_valuation φ ⊆ U.exists_spanning_families_of_power_bound (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.exists_spanning_families_of_power_bound (s • φ)) : ℝ) ≤ C * s ^ n

def mv_polynomial_absolute_value_condition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X n) (J : X → ℂ), U.radial_contraction_and_connected →
  U.has_unit_multiplier V J → V.radial_contraction_and_connected ∧ (∀ B, U.SeparatedBasisData B → V.SeparatedBasisData B) ∧ (∀ φ, U.IsMeromorphicUnitAtCusp φ → V.IsMeromorphicUnitAtCusp φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.Isc_100 π d → V.Isc_100 π d ∧
    (∀ f, (U.pull π).DifferentiablePointGerm f → (V.pull π).DifferentiablePointGerm f) ∧ (∀ f, (U.pull π).is_differentiable_function f → (V.pull π).is_differentiable_function f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).paired_integrals_eq_diagonal g = (U.pull π).paired_integrals_eq_diagonal fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).exists_spanning_families_of_power_bound φ, ∃ g ∈ (U.pull π).exists_spanning_families_of_power_bound φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).derivation_coordinate_valuation φ, ∃ g ∈ (U.pull π).derivation_coordinate_valuation φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).exists_spanning_families_of_power_bound φ) = dim ((U.pull π).exists_spanning_families_of_power_bound φ) ∧ dim ((V.pull π).derivation_coordinate_valuation φ) = dim ((U.pull π).derivation_coordinate_valuation φ)

def BoundaryClosedFlags.Indep {X ι : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def ratio_coordinates_on_nonvanishing_domain : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (g : X → ℂ), U.radial_contraction_and_connected →
  U.is_differentiable_function g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.has_unit_multiplier V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.is_differentiable_function (f i)) → U.is_differentiable_function h → U.Indep f h →
    ∃ V J, U.has_unit_multiplier V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def finite_support_field_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.radial_contraction_and_connected → (∀ i, U.is_differentiable_function (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : BoundaryClosedFlags X n) (J h : X → ℂ) (C : ℝ), U.has_unit_multiplier V J ∧ U.is_differentiable_function h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      sq_le_sum_norm_pow_sq W x ≤ C * (‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ C * sq_le_sum_norm_pow_sq W x

def meromorphic_factor (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def meromorphic_domain (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def BoundaryClosedFlags.boundary_chart_condition {X ι : Type} [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (meromorphic_domain (e i) r) ∧
    ∀ s ∈ meromorphic_domain (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = meromorphic_factor (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ meromorphic_domain (e z.1) r ∧ σ z.1 z.2 = x

def complex_pullback_growth_condition {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def meromorphic_extension_condition_8 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1), C.radial_contraction_condition →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.boundary_chart_condition β e σ r

def meromorphic_derivative_condition_1 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  (∀ f i, C.DifferentiablePointGerm f → DifferentiableOn ℂ (f ∘ σ i) (meromorphic_domain (e i) r)) ∧
  (∀ f, C.DifferentiablePointGerm f → (C.is_differentiable_function f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.regular_real_function φ → ∃ a : ℤ, complex_pullback_growth_condition (σ i) φ a) ∧ (∀ φ i, C.IsMeromorphicUnitAtCusp φ → ∃ a, complex_pullback_growth_condition (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, complex_pullback_growth_condition (σ i) φ (a i)) → C.boundary_control φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.finrank_adjoin_le_card_of_galois_labels) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.paired_integrals_eq_diagonal (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in meromorphic_domain (e i) (r / 2), g (σ i s) * ‖deriv (meromorphic_factor (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def ValuedSubspaceLaws : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1), C.radial_contraction_condition →
  (∀ φ δ, C.boundary_control φ δ → C.residue_degree_eq_finrank_of_surjective φ = δ) ∧ C.residue_degree_eq_finrank_of_surjective C.α = C.finrank_adjoin_le_card_of_galois_labels ∧
  (∀ f, C.is_differentiable_function f → (∀ x ∈ C.Ω, f x ≠ 0) → C.residue_degree_eq_finrank_of_surjective (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.SeparatedBasisData B → 0 ≤ C.residue_degree_eq_finrank_of_surjective B) ∧ ∀ φ, C.IsMeromorphicUnitAtCusp φ → C.boundary_control φ (C.residue_degree_eq_finrank_of_surjective φ) ∧
    (∀ c : ℝ, C.residue_degree_eq_finrank_of_surjective (c • φ) = c * C.residue_degree_eq_finrank_of_surjective φ) ∧
    (∀ ψ, C.IsMeromorphicUnitAtCusp ψ → C.residue_degree_eq_finrank_of_surjective (φ + ψ) = C.residue_degree_eq_finrank_of_surjective φ + C.residue_degree_eq_finrank_of_surjective ψ ∧ (C.Le φ ψ → C.residue_degree_eq_finrank_of_surjective φ ≤ C.residue_degree_eq_finrank_of_surjective ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.Isc_100 π d →
      (C.pull π).residue_degree_eq_finrank_of_surjective (φ ∘ π) = d * C.residue_degree_eq_finrank_of_surjective φ

end w_arith.PolynomialLinearAlgebra_1
