module
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362
public import P.BoundedPolynomialPresentation_M11539

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Module Polynomial IntermediateField w_arith.V Finset Corollaries_1.Curves_1

structure Med_100 (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  pow_zero_eq : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  trace_power_specialization : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  transition_compatibility : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  trace_dual_basis_mul : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  derivation_eq : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def plane_parametrization_condition (k : Type) [Field k] [Algebra k K] (t s : K) : Prop :=
  s • KaehlerDifferential.D k K t ∈ joint_arithmetic_bounds k K

abbrev Med_100.sta_100 (𝓑 : Med_100 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def Med_100.gram_form_eq_quadratic_of_sum (𝓑 : Med_100 k K) (a : 𝓑.sta_100) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def Med_100.Smooth_1 (𝓑 : Med_100 k K) : Prop := ∀ a, plane_parametrization_condition k 𝓑.t (𝓑.gram_form_eq_quadratic_of_sum a)

structure DerivationEmbeddingFamily (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  partial_coordinate : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] DerivationEmbeddingFamily.field DerivationEmbeddingFamily.charZero DerivationEmbeddingFamily.algebra

def DerivationEmbeddingFamily.embedding_subfield {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : DerivationEmbeddingFamily D ι) (I : Set ι) :
    IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

def derivation_embedding_entry_1 {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) (j : 𝓑.sta_100 ⊕ ι)
    (a : 𝓑.sta_100) : P.L :=
  P.x j (𝓑.gram_form_eq_quadratic_of_sum a)

end Defs

def absolute_value_valuation_compatibility_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : Med_100 k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def dedekind_extension_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def reduced_period_basis_and_differential_laws : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K),
  LinearIndependent k 𝓑.gram_form_eq_quadratic_of_sum ∧ (∀ s, plane_parametrization_condition k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.gram_form_eq_quadratic_of_sum)) ∧
    Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K ≤ Fintype.card 𝓑.sta_100 ∧
      (𝓑.Smooth_1 → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K = Fintype.card 𝓑.sta_100) ∧
        Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def valuation_absolute_value_comparison_1 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : Med_100 k K, 𝓑.t = t ∧ 𝓑.Smooth_1

def BoundedCurveFrames (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → plane_parametrization_condition k t s → plane_parametrization_condition k t (t * s) →
    ∀ σ : Fin (Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K) → K, LinearIndependent k σ → (∀ a, plane_parametrization_condition k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K) ∧
        IntegralProjectiveFamily G t (∑ a : Fin (Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K), (e : K) ^ (a : ℕ) * σ a) ∧
        DegreeLe_1 G (n (Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K)) ∧ G.IsPrimitive

def SeparatingFormFamily : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, plane_parametrization_condition k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : FieldValuedPoint K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def invariant_set_absolute_valuation_condition : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  IsCurveFunctionField k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E)
    (y : K →ₐ[k] E), IsCurveFunctionField L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def valuation_comparison_condition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (DerivationEmbeddingFamily D ι)

def partial_derivation_extension : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : DerivationEmbeddingFamily D ι) (P' : DerivationEmbeddingFamily D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def absolute_value_valuation_compatibility_13 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : DerivationEmbeddingFamily D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def tower_pairing_reduction : Prop := dedekind_extension_property → reduced_period_basis_and_differential_laws
def absolute_value_valuation_compatibility_3 : Prop := absolute_value_valuation_compatibility_5 → dedekind_extension_property → valuation_absolute_value_comparison_1
def exists_bounded_curve_frames_of_valuations : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∃ n, BoundedCurveFrames n
def exists_differential_system_1 : Prop := invariant_set_absolute_valuation_condition → valuation_comparison_condition_5
def riemann_roch_dimension_formula : Prop := absolute_value_valuation_compatibility_5 → dedekind_extension_property → reduced_period_basis_and_differential_laws → sharp_uniform_mordell_count ∧ sharp_uniform_mordell_condition

end w_arith.tower_pairing_criterion
