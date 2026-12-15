import P.LogarithmicFieldHeight_M88203
import P.AnalyticLocalSection_M43986

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.One (lead)
open w_arith.AllDegreesForm_1 (logarithmic_field_height logarithmic_height_finite_place_condition)
open AbcStatement_1 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def finite_place_lattice (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def matrix_vector_height (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def ModularScaleParameters (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def matrix_compatibility_1 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ finite_place_lattice V Φ ∧ ∀ a ∈ finite_place_lattice V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      matrix_vector_height V (fun i => C i k) ≤ matrix_vector_height V a
end Defs

def uniform_denominator : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ finite_place_lattice V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def finite_lattice_vectors_of_bounded_height : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S →
  ∀ R : ℝ, {a | a ∈ finite_place_lattice V Φ ∧ matrix_vector_height V a ≤ R}.Finite

def exists_compatible_matrix_of_modular_scale : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∃ C, matrix_compatibility_1 V Φ C

def archimedean_matrix_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ matrix_vector_height V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < matrix_vector_height V a)

def monotone_column_height_of_compatible_matrix : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), matrix_compatibility_1 V Φ C →
  Monotone fun k => matrix_vector_height V (fun i => C i k)

def integral_field_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∀ C, matrix_compatibility_1 V Φ C → ∀ k,
  matrix_vector_height V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * logarithmic_field_height F)

def has_integral_basis_1 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), ModularScaleParameters V Φ S → ∀ C, matrix_compatibility_1 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (matrix_vector_height V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def finite_place_matrix_reduction : Prop := uniform_denominator → finite_lattice_vectors_of_bounded_height
def integral_field_of_number_field_integrality : Prop := finite_lattice_vectors_of_bounded_height → exists_compatible_matrix_of_modular_scale
def arithmetic_integrality_condition_1 : Prop := logarithmic_height_finite_place_condition → integral_field_bound

end w_arith.FixedDegree_1
