module
public import P.HomogeneousOppositeMap_M81460
public import P.ExistsAlgClosedValuationExtension_M83298
public import P.CoordinateMinor_M82343

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.One w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def filtered_witt_bound (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, rational_place_norm none (u l / x l) ≤ ε) fun q => finite_place_vector_condition q x u

def rational_matrix_bound_3 (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, filtered_witt_bound w 1 x ((C' * V + C * U) a)) → rational_place_norm w C.det ≤ Real.exp (-o w)

def ContractingGradedExpansion (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, filtered_witt_bound w 1 x (c ᵥ* V) → rational_place_norm w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def rational_linear_approximation (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ ContractingGradedExpansion x V ε θ

def IndependentLatticeFrame (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, filtered_witt_bound w ε x ((e * V) i)

def jacobian_minor {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def empty_row_matrix (ι : Type) : Matrix Empty ι ℚ := 0

def graded_expansion_absolute_value_independence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, filtered_witt_bound w 1 x u ↔ ∀ l, rational_place_norm w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (filtered_witt_bound w ε x u → ∀ l, (rational_place_norm w (x l) ≤ 1 → rational_place_norm w (u l) ≤ w.elim ε fun _ => 1) ∧
      rational_place_norm w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, rational_place_norm w (u l / x l) ≤ 1) → filtered_witt_bound w 1 x u)

def valuation_comparison_hypothesis : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (jacobian_minor x V I).det ≠ 0 ∧ ∀ a l, w (((jacobian_minor x V I)⁻¹ * V) a l / x l) ≤ 1

def rational_matrix_bound_transfer_and_empty_rows : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      rational_matrix_bound_3 (x' ∘ j) V U G → rational_matrix_bound_3 x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (rational_matrix_bound_3 x V (empty_row_matrix ι) G ↔ G ≤ 0) ∧ (rational_matrix_bound_3 x (empty_row_matrix ι) V G → matrix_coordinate_bound x V G)

def independence_bound_2 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → rational_matrix_bound_3 x (fromRows V W) U G → rational_matrix_bound_3 x V W G' →
    rational_matrix_bound_3 x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def absolute_independence_bound : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', filtered_witt_bound w 1 x (c ᵥ* V + y ᵥ* U) → filtered_witt_bound w 1 x (c' ᵥ* V + y' ᵥ* U) →
    rational_place_norm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → rational_matrix_bound_3 x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def polynomial_system_elimination_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → rational_linear_approximation x V ε ∨ IndependentLatticeFrame x V (12 ^ card κ / ε)

def absolute_value_independence_condition_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → ContractingGradedExpansion x V (Real.exp Λ) θ → ¬ rational_matrix_bound_3 x (empty_row_matrix ι) V G → ∀ I,
  (jacobian_minor x V I).det ≠ 0 → logHeight ((jacobian_minor x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def padic_valuation_exceptional_prime_bound : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def independent_family_bound : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → rational_matrix_bound_transfer_and_empty_rows
def independence_lower_bound : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → independence_bound_2
def linear_combination_bound : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → absolute_independence_bound
def prime_absolute_value_condition_15 : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → small_dual_vector_or_bounded_matrix → graded_expansion_absolute_value_independence → valuation_comparison_hypothesis → polynomial_system_elimination_condition
def linear_form_abs_bound : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → absolute_value_independence_condition_2

end w_arith.V.number_field_polynomial_2
