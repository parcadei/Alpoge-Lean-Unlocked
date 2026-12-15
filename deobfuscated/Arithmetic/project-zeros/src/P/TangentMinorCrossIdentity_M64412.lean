module

public import P.Core_M84332

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

section binary_value_condition_2
variable {k : Type} [Field k] {ι : Type}
def polynomial_pair_index (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def projective_polynomial_combination (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def finite_place_order (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def submodule_le_of_prime_scale (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if projective_polynomial_combination l f g = 0 then a else min (a : ℤ) (2 * finite_place_order b (polynomial_pair_index f g) (projective_polynomial_combination l f g) - a)
def weighted_order_difference (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, submodule_le_of_prime_scale (a v) (b v) (l v) f g - 2 * polynomial_pair_index f g
def weighted_order_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := weighted_order_difference a N id id f g
open Classical in
def tangent_minor_cross_identity (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def rational_map_apply (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (tangent_minor_cross_identity (f.coeff (polynomial_pair_index f g)) (g.coeff (polynomial_pair_index f g))) fun v => tangent_minor_cross_identity (f.eval v) (g.eval v)
def local_reconstruction_condition (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → weighted_order_sum a N f' g' ≤ weighted_order_sum a N f g
end binary_value_condition_2

section Split
variable {k : Type} [Field k] {ι : Type}
def is_analytic_evaluation (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, projective_polynomial_combination (l v) x y = 0 ∨ 2 * n v ≤ finite_place_order (b v) D (projective_polynomial_combination (l v) x y)
def weighted_root_polynomial (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def projective_residues (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end Ari_102.PrimeLocalAnalysis
