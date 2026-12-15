import P.OrderedRootData_M33554
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial IntermediateFieldIndependence_2

structure ComplexFieldWithCoordinates : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [has_100 : IsCurveFunctionField ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] ComplexFieldWithCoordinates.field ComplexFieldWithCoordinates.alg ComplexFieldWithCoordinates.has_100

def frobenius_filtration_independence_bound (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (hol_100 k f).divisor_degree_1.toNat

def cont_diff_and_polynomial_of_linear_generators (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace ComplexFieldWithCoordinates
variable (C : ComplexFieldWithCoordinates)

def PolynomialGrowthFiltration (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def power_series_evaluation_condition (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def bounded_aeval_of_common_denominator (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (cont_diff_and_polynomial_of_linear_generators D fun m => y (true, m)) / aeval C.z (cont_diff_and_polynomial_of_linear_generators D fun m => y (false, m))

end ComplexFieldWithCoordinates

variable (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates)

def TranscendentalParameter : Prop := (∃ n : Γ.P → ℕ, SublatticeShiftAndTailConditions n ∧ ∀ π x, (C π x).PolynomialGrowthFiltration (n π)) ∧
  matrix_abs_value (Γ.exists_exponential_counting_parameters fun _ => Fin 2) fun π x => (C π x.1).power_series_evaluation_condition x.2

def compatible_field_section (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, SublatticeShiftAndTailConditions e ∧ ∀ π x, frobenius_filtration_independence_bound ℂ (φ π x) ≤ e π) ∧
  matrix_abs_value (Γ.linear_differential_operator_identity.exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).bounded_aeval_of_common_denominator p.2 x.2

def place_family_compatible (Q : ∀ π x, Place_1 ℂ (C π x).K) : Prop :=
  matrix_abs_value (Γ.linear_differential_operator_identity.exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).finrank_le_sum_local_contributions 1 ((C p.1 x.1).bounded_aeval_of_common_denominator p.2 x.2)

def coordinate_family_compatible (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  compatible_field_section (Γ.exists_common_coordinate_indexing W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def place_family_condition_1 (W : Γ.P → Type) (Q : ∀ π x, W π → Place_1 ℂ (C π x).K) : Prop :=
  place_family_compatible (Γ.exists_common_coordinate_indexing W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : AnalyticLocalSection}

abbrev Hom.transcendental_second_coordinate (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) : ∀ π, Γ'.X π → ComplexFieldWithCoordinates := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem TranscendentalParameter.pull (h : TranscendentalParameter Γ C) (ρ : Hom Γ' Γ) : TranscendentalParameter Γ' (ρ.transcendental_second_coordinate C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.inertia_action_of_finite_order, fun _ _ => d _ _⟩, h.pull (ρ.exists_exponential_counting_parameters _)⟩

theorem compatible_field_section.pull {φ} (h : compatible_field_section Γ C φ) (ρ : Hom Γ' Γ) : compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.inertia_action_of_finite_order, fun _ _ => d _ _⟩, h.pull (ρ.linear_differential_operator_identity.exists_exponential_counting_parameters _)⟩

theorem place_family_compatible.pull {Q} (h : place_family_compatible Γ C Q) (ρ : Hom Γ' Γ) : place_family_compatible Γ' (ρ.transcendental_second_coordinate C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  matrix_abs_value.pull h (ρ.linear_differential_operator_identity.exists_exponential_counting_parameters _)

theorem compatible_field_section.congr {φ ψ} (h : compatible_field_section Γ C φ) (e : ∀ π x, ψ π x = φ π x) : compatible_field_section Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem coordinate_family_compatible.pull {W φ} (h : coordinate_family_compatible Γ C W φ) (ρ : Hom Γ' Γ) :
    coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := compatible_field_section.pull h (ρ.exists_common_coordinate_indexing W)

theorem place_family_condition_1.pull {W Q} (h : place_family_condition_1 Γ C W Q) (ρ : Hom Γ' Γ) :
    place_family_condition_1 Γ' (ρ.transcendental_second_coordinate C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := place_family_compatible.pull h (ρ.exists_common_coordinate_indexing W)

theorem coordinate_family_compatible.pullback_of_parameter_condition {W φ} (h : coordinate_family_compatible Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := compatible_field_section.pull h (ρ.toPairedCoordinateIndices j)

theorem place_family_condition_1.pullback_of_parameter_condition {W Q} (h : place_family_condition_1 Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    place_family_compatible Γ' (ρ.transcendental_second_coordinate C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := place_family_compatible.pull h (ρ.toPairedCoordinateIndices j)

theorem coordinate_family_compatible.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : coordinate_family_compatible Γ C W φ :=
  h _ (.reindex_projection Γ W) fun p => p.2

theorem place_family_condition_1.intro {W : Γ.P → Type} {Q : ∀ π x, W π → Place_1 ℂ (C π x).K} (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), place_family_compatible Γ' (ρ.transcendental_second_coordinate C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : place_family_condition_1 Γ C W Q :=
  h _ (.reindex_projection Γ W) fun p => p.2

end w_arith.EffectiveForm_1
