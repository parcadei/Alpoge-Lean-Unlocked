import P.Space_M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

structure BoundaryClosedFlags (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → Space_1 n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def sq_le_sum_norm_pow_sq {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := exists_bounded_radical_certificate fun i => W i x

namespace BoundaryClosedFlags
variable {X X' : Type} {n : ℕ} (U : BoundaryClosedFlags X n)

def exists_nearby_value_with_bounded_finset (ξ : Space_1 n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def finrank_adjoin_le_card_of_galois_labels : ℕ := ⨆ ξ, (U.exists_nearby_value_with_bounded_finset ξ).ncard

def α (x : X) : ℝ := Real.log (1 + exists_bounded_radical_certificate (U.p x))

def paired_integrals_eq_diagonal (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : BoundaryClosedFlags X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def vanishing_of_torsion_vanishing {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (sq_le_sum_norm_pow_sq g x) ^ (-c) * ENNReal.ofReal ((1 + exists_bounded_radical_certificate (U.p x)) ^ m)⁻¹

def slice (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1)) : BoundaryClosedFlags X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def exists_branched_fibers_and_pullback (U : BoundaryClosedFlags X (n + 1)) (L : Space_1 (n + 1) × Space_1 (n + 1)) : BoundaryClosedFlags X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def boundary_control (C : BoundaryClosedFlags X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : Space_1 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + exists_bounded_radical_certificate s)| ≤ c

def residue_degree_eq_finrank_of_surjective (C : BoundaryClosedFlags X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.boundary_control φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def radial_contraction_condition : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.exists_nearby_value_with_bounded_finset ξ).Finite

def radial_contraction_and_connected : Prop := U.radial_contraction_condition ∧ IsConnected U.Ω

def Isc_100 (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def evaluation_chart_condition (O : Set (Space_1 n)) (σ : Space_1 n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def DifferentiablePointGerm (f : X → ℂ) : Prop := ∀ O σ, U.evaluation_chart_condition O σ → DifferentiableOn ℂ (f ∘ σ) O

def is_differentiable_function (f : X → ℂ) : Prop := U.DifferentiablePointGerm f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def exists_polynomial_of_independent_ratios (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.DifferentiablePointGerm f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def exists_spanning_families_of_power_bound (φ : X → ℝ) : Set (X → ℂ) := U.exists_polynomial_of_independent_ratios fun x => ENNReal.ofReal (Real.exp (-φ x))

def derivation_coordinate_valuation (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.DifferentiablePointGerm f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def SeparatedBasisData (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.is_differentiable_function (W i)) ∧
  ∀ x ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq W x ∧ B x = Real.log (sq_le_sum_norm_pow_sq W x)

def regular_real_function (φ : X → ℝ) : Prop := ∃ B B', U.SeparatedBasisData B ∧ U.SeparatedBasisData B' ∧ φ = B - B'

def IsMeromorphicUnitAtCusp (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.SeparatedBasisData B}

def EffectiveForm_1 (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.derivation_coordinate_valuation ((k : ℝ) • β), h ≠ 0

def compact_chart_density_gluing (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def has_unit_multiplier (V : BoundaryClosedFlags X n) (J : X → ℂ) : Prop := V.radial_contraction_condition ∧ V.Ω.Nonempty ∧
  (∃ h, U.is_differentiable_function h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.is_differentiable_function f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.is_differentiable_function f → V.is_differentiable_function f) ∧ V.is_differentiable_function J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.evaluation_chart_condition O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def prime_matrix_condition_of_siegel_geometry (C : BoundaryClosedFlags X 1) : ℤ := dim (C.exists_spanning_families_of_power_bound C.α) - C.finrank_adjoin_le_card_of_galois_labels

end BoundaryClosedFlags

def exists_finite_coordinates_of_rel_prime : (n : ℕ) → Filter (Space_1 (n + 1) × Space_1 (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (Space_1 (n + 2)))).bind fun a => (exists_finite_coordinates_of_rel_prime n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure GradedTopologicalSpace (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → Space_1 d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] GradedTopologicalSpace.top

variable {X X' : Type} {n d : ℕ}

abbrev GradedTopologicalSpace.Over (E : GradedTopologicalSpace d) (y : X → Space_1 d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def GradedTopologicalSpace.proj (E : GradedTopologicalSpace d) (y : X → Space_1 d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def BoundaryClosedFlags.boundary_flag_compatible (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.is_differentiable_function fun x => y x i

def pullback_coordinate_condition (y : X → Space_1 d) (π : X' → X) : Prop := ∃ (E : GradedTopologicalSpace d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def exists_bounded_degree_map (y : X → Space_1 d) (x : X) : ℝ := Real.log (exists_bounded_radical_certificate (y x))

def exists_aeval_compatible_specialization (y : X → Space_1 d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (exists_bounded_degree_map y x - Real.log (‖y x i - y x j‖ ^ 2))

end w_arith.PolynomialLinearAlgebra_1
