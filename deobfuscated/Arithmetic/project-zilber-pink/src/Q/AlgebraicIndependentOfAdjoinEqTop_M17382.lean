module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Q.ZMod_Finset_M04127
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def algebraic_independent_of_adjoin_eq_top (p : Prop) : F := if p then 1 else 0
lemma indep_congr_1 (a : F) : algebraic_independent_of_adjoin_eq_top (a = 1) = a := by
  unfold algebraic_independent_of_adjoin_eq_top
  split_ifs with h
  · exact h.symm
  · fin_cases a
    · rfl
    · exact (h rfl).elim

def depends_on_one_coordinate {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma depends_on_one_coordinate.exists_complex_lattice_realization (i : ι) : depends_on_one_coordinate fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma depends_on_one_coordinate.const [Nonempty ι] (c : F) : depends_on_one_coordinate fun _ : ι → F => c :=
  ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma depends_on_one_coordinate.map (h : depends_on_one_coordinate Φ) (ψ : F → F) : depends_on_one_coordinate fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma depends_on_one_coordinate.exists_polynomial_lift_with_support (h : depends_on_one_coordinate Φ) (r : ι → κ) : depends_on_one_coordinate fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma depends_on_one_coordinate.depends_on_one_coordinate_dite {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F}
    {g : ¬ p → (ι → F) → F} (hf : ∀ h, depends_on_one_coordinate (f h))
    (hg : ∀ h, depends_on_one_coordinate (g h)) : depends_on_one_coordinate fun x => if h : p then f h x else g h x := by
  by_cases hp : p
  · simpa only [dif_pos hp] using hf hp
  · simpa only [dif_neg hp] using hg hp

def integral_field_realization_norm_of_coords {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma binary_encoding_lt_two_pow {n} (a : Fin n → F) : integral_field_realization_norm_of_coords a < 2 ^ n := Fin.isLt _
lemma binary_encoding_eq_sum {n} (a : Fin n → F) : integral_field_realization_norm_of_coords a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma binary_encoding_injective {n} : Function.Injective (integral_field_realization_norm_of_coords (n := n)) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
