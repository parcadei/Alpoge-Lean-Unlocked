import P.ConstantH_M44363

namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

def list_computability_condition_2 : Prop := ∀ (T : w_arith.FiniteVariableData), T.AdmissibleHeightParameters → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem k') ∧ (r.K T.o).box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem k') ∧ matrix_list_prod_bound (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem k') ∧ matrix_list_prod_bound f.P ≤ T.k ∧
    (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t r.z {f.ϖ} r.θ) : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)).box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem k')

def list_computability_condition : Prop := ∀ (T : w_arith.FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.AdmissibleHeightParameters → 1 ≤ Q → 0 < J → w_arith.E.AdmissibleExponentData T Q J q y e → ∀ v l, 0 ≤ w_arith.derivation_finset_prod (y v l) / J ∧ w_arith.derivation_finset_prod (y v l) / J ≤ 3

def recursive_list_hypothesis : Prop := ∀ (T : w_arith.FiniteVariableData) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → w_arith.E.AdmissibleExponentData T Q' J q y e → w_arith.E.AdmissibleExponentData T Q J q y e

def list_computation_condition : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def list_computability_1 : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def list_computability_condition_1 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def list_algorithm_condition : Prop := ∀ (k F m : ℕ) (A finite_sequence_average : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → finite_sequence_average ≤ 1 → 1 ≤ F * finite_sequence_average →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * finite_sequence_average

def list_complexity_condition : Prop := ∀ (k F m p : ℕ) (finite_sequence_average σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * finite_sequence_average → finite_sequence_average ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ finite_sequence_average * σ ∧ (finite_sequence_average * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def list_encoding_condition : Prop := ∀ BoundedIntegralSolution FP : ℕ → ℕ, Computable BoundedIntegralSolution → Computable FP → Monotone BoundedIntegralSolution → Monotone FP →
  Computable (fun k => FP (2 * k * BoundedIntegralSolution (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * BoundedIntegralSolution (20 * k ^ 4)) + 1)

end w_arith.E.PrimeListAlgorithms
