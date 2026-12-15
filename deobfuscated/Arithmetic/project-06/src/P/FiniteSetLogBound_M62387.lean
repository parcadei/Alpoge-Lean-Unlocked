import P.ConstantH_M44363
import P.Tower_M26075
import P.AffineChartOfStalkCondition_M73618

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.Tow_100
open E Ari_102 Ari_102.number_field_zeta_condition MvPolynomial translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

def iteration_bound_condition (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : FiniteVariableData) (a : ℕ), T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → finite_variable_packing_condition T (F a T.k) (F a T.k)

def uniform_cardinality_bound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def logarithmic_sum_bound : Prop := ∀ F, iteration_bound_condition F → uniform_cardinality_bound finite_atlas_condition (prime_level_bound_of_quaternary_bound F)

def finite_log_condition_1 : Prop := ∀ F, uniform_cardinality_bound finite_atlas_condition F → uniform_cardinality_bound DifferentialHypotheses (recursive_index_bound F)

def finite_log_condition_4 : Prop := ∀ B, uniform_cardinality_bound DifferentialHypotheses B → ∀ d t : ℕ, AbcStatement_1.EtaleSolution d (1 / (t + 1)) (finite_family_bound_of_bounds B d t)

def finite_set_log_bound : Prop :=
  ∀ d t : ℕ, degree_step_bound d t < AbcStatement_1.tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def finite_log_estimate : Prop := ∀ n A x : ℕ, A < AbcStatement_1.tower_1 3 x → AbcStatement_1.EtaleSolution 1 (1 / (n + 1)) A →
  AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 4 (x + 1) : ℕ)

end w_arith.Tow_100
