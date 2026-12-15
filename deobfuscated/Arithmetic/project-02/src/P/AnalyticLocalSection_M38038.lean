import P.ExistsIterateCloseToConstant_M09754
import P.ExistsUniformTraceBound_M87425

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

structure GrowthDualityHypotheses : Prop where
  code : bombieri_lang_height_bound_2
  multivariate_polynomial_data_2 : ComputablePredicateClosure
  enum : REPredClosure
  presentation_polynomials : ComputableFiniteFamilies
  computation_data : ComputablePredicateRules
  term : ComputableRingExprRules
  empty : polynomial_lifting_condition_4
  bounded : V.EffectiveForm_1.bombieri_lang_height_conjecture_1

def SamePowerClasses {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def bounded_locus_condition {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List Sea_100) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ siegel_scale_estimate E fun i => (v i).elim 0 y

structure AnalyticLocalSection : Type 2 where
  P : Type
  [size : Pol_100 P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] AnalyticLocalSection.size

structure Hom (Γ' Γ : AnalyticLocalSection) : Type 1 where
  par : Γ'.P → Γ.P
  inertia_action_of_finite_order : SublatticeShiftAndTailConditions par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace AnalyticLocalSection

abbrev exists_valuation_adapted_coordinates (P : Type) [Pol_100 P] : AnalyticLocalSection := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : AnalyticLocalSection)

abbrev exists_common_coordinate_indexing (J : Γ.P → Type) : AnalyticLocalSection :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev linear_differential_operator_identity : AnalyticLocalSection := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev exists_exponential_counting_parameters (W : Γ.P → Type) : AnalyticLocalSection := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : AnalyticLocalSection := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end AnalyticLocalSection

namespace Hom
variable {Γ Γ' Γ'' : AnalyticLocalSection}

def exists_root_reflection_matrix (Γ : AnalyticLocalSection) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.inertia_action_of_finite_order.comp ρ'.inertia_action_of_finite_order,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def reindex_projection (Γ : AnalyticLocalSection) (J : Γ.P → Type) : Hom (Γ.exists_common_coordinate_indexing J) Γ :=
  ⟨fun p => p.1, .finsum_sigma_of_finite_support .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def period_uniformization_nat_cast (Γ : AnalyticLocalSection) : Hom Γ.linear_differential_operator_identity Γ := ⟨fun p => p.1, .exists_level_three_translate .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def family_projection (Γ : AnalyticLocalSection) (W : Γ.P → Type) : Hom (Γ.exists_exponential_counting_parameters W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def extension_to_section (Γ : AnalyticLocalSection) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toPairedCoordinateIndices (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.exists_common_coordinate_indexing J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.inertia_action_of_finite_order.bounded_sum_sigma_lift j, ρ.pt, ρ.var, ρ.rep⟩

def induced_differential_operator (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : SublatticeShiftAndTailConditions n) : Hom Γ' Γ.linear_differential_operator_identity :=
  ⟨fun π => (ρ.par π, n π), ρ.inertia_action_of_finite_order.exi_114 h, ρ.pt, ρ.var, ρ.rep⟩

def exists_common_coordinate_indexing (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.exists_common_coordinate_indexing fun π => J (ρ.par π)) (Γ.exists_common_coordinate_indexing J) :=
  ((reindex_projection Γ' _).trans ρ).toPairedCoordinateIndices fun p => p.2

def linear_differential_operator_identity (ρ : Hom Γ' Γ) : Hom Γ'.linear_differential_operator_identity Γ.linear_differential_operator_identity := ((period_uniformization_nat_cast Γ').trans ρ).induced_differential_operator (n := fun p => p.2) (.snd .id')

def exists_exponential_counting_parameters (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.exists_exponential_counting_parameters fun π => W (ρ.par π)) (Γ.exists_exponential_counting_parameters W) :=
  ⟨ρ.par, ρ.inertia_action_of_finite_order, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : AnalyticLocalSection)

def matrix_abs_value (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, bounded_locus_condition (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def scalar_family_condition (φ : ∀ π, Γ.X π → ℂ) : Prop := matrix_abs_value (Γ.exists_exponential_counting_parameters fun _ => Unit) fun π x => x.2 () = φ π x.1

def parameterized_family_condition (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := scalar_family_condition (Γ.exists_common_coordinate_indexing W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : AnalyticLocalSection}

theorem bounded_locus_condition.exists_polynomial_lift_with_support {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (e : V → V') :
    bounded_locus_condition b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem matrix_abs_value.pull {R} (h : matrix_abs_value Γ R) (ρ : Hom Γ' Γ) : matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.inertia_action_of_finite_order, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.exists_polynomial_lift_with_support (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem matrix_abs_value.congr {R S} (h : matrix_abs_value Γ R) (e : ∀ π x, S π x ↔ R π x) : matrix_abs_value Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem scalar_family_condition.pull {φ} (h : scalar_family_condition Γ φ) (ρ : Hom Γ' Γ) : scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  matrix_abs_value.pull h (ρ.exists_exponential_counting_parameters _)

theorem scalar_family_condition.congr {φ ψ} (h : scalar_family_condition Γ φ) (e : ∀ π x, ψ π x = φ π x) : scalar_family_condition Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem parameterized_family_condition.pull {W φ} (h : parameterized_family_condition Γ W φ) (ρ : Hom Γ' Γ) :
    parameterized_family_condition Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := scalar_family_condition.pull h (ρ.exists_common_coordinate_indexing W)

theorem parameterized_family_condition.pullback_of_parameter_condition {W φ} (h : parameterized_family_condition Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := scalar_family_condition.pull h (ρ.toPairedCoordinateIndices j)

theorem parameterized_family_condition.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), scalar_family_condition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : parameterized_family_condition Γ W φ :=
  h _ (.reindex_projection Γ W) fun p => p.2

def uniform_complex_relation {P : Type} [Pol_100 P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  matrix_abs_value ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) fun π x => R π x.2

end w_arith.EffectiveForm_1
