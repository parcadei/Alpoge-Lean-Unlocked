import P.HeightConditionOfBombieriLangBound_M91508
import P.SharpInequalityAt_M24050
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

noncomputable section

namespace ExplicitBounds_1

open NumberField Height Module AbcStatement_1

def der_117 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun a i => d a (u i) / u i).det

structure _root_.w_arith.V.FieldValuedPoint (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def _root_.w_arith.V.FieldValuedPoint.val {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def _root_.w_arith.V.adelic_height {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure FieldWithIntermediateField : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  local_field_condition_5 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] FieldWithIntermediateField.field FieldWithIntermediateField.charZero

def absolute_height_condition_13 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    IsTranscendenceBasis κ T → ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧
      ∀ i j, D i (T j) = if i = j then 1 else 0

def absolute_value_estimate_8 : Prop :=
  ∀ (X : FieldWithIntermediateField) (K₀ : Type) [Field K₀] [CharZero K₀],
    (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
    (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
    ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
    (∀ a, der_117 aev_100 (u a) ≠ 0) →
      ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
        ∀ (F : Type) [Field F] (z : w_arith.V.FieldValuedPoint X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
          ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) →
            ∀ a, ∃ e : Fin X.s → Fin n, z.val (der_117 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
              w (z.val ψ * z.val (ι (der_117 aev_100 (u a)))) ≤
                N * μ * w (z.val (der_117 X.D (ι ∘ u a ∘ e))) ∧
              (IsNonarchimedean w → w (z.val ψ * z.val (ι (der_117 aev_100 (u a)))) ≤
                μ * w (z.val (der_117 X.D (ι ∘ u a ∘ e))))

def degree_set_condition (𝒟 : Set ℕ) : Prop :=
  ∀ (X : FieldWithIntermediateField), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β i, ξ β i ≠ 0) → (∀ β, der_117 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧
      ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (z : w_arith.V.FieldValuedPoint X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) →
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
            (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
            δ * d * J ≤ w_arith.V.adelic_height (fun β => z.val (der_117 X.D (ξ β)))
              (fun β i => z.val (ξ β i)) a b →
            ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧ MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def uniform_error_condition_4 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
    (∀ β i, u β i ≠ 0) → (∀ β, P.der_117 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : w_arith.V.FieldValuedPoint P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        w_arith.V.adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def number_field_absolute_value_bound_22 : Prop := witt_lift_valuation_condition → smooth_hypersurface_extra_equation

end ExplicitBounds_1
