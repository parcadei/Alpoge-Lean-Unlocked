import P.FieldValuedPoint_M24945

section

noncomputable section
namespace ExplicitBounds_1.height_bound_with_error
open NumberField Height Module AbcStatement_1 MvPolynomial

structure Fra_100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  section_derivative_matrix_ne_zero : ∀ β, P.der_117 (u β) ≠ 0

attribute [instance] Fra_100.fintype

def point_height (P : Pair) {F : Type} [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace Fra_100
variable {P : Pair} (𝒰 : Fra_100 P)

abbrev sta_100 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def witt_level_evaluation : 𝒰.sta_100 → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.der_117 (𝒰.u β))

end Fra_100

def log_height_coord_le_of_first_eq_one : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def height_approximation_condition_1 : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      w_arith.V.adelic_height j u a b ≤ ∑ β, logHeight₁ (j β)

def weighted_eval_absolute_value_condition : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', w_arith.V.adelic_height j u a b ≤
      w_arith.V.adelic_height j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def Dominates_1 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end ExplicitBounds_1.height_bound_with_error
