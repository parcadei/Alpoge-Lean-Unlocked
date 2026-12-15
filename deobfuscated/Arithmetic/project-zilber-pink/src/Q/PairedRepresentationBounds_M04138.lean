module
public import Q.ExistsBoundedColumnMap_M05996
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace FiniteCombinatorics_1
open Finset FiniteModularCombinatorics
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D OrthogonalMatrixSplitting X : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting]

abbrev ArithmeticCompatibility (D OrthogonalMatrixSplitting : Type) := (Bool × D × D) ⊕ OrthogonalMatrixSplitting
abbrev PairedRepresentationBounds (D OrthogonalMatrixSplitting : Type) := D × D × D × OrthogonalMatrixSplitting
abbrev finite_pair_index_1 (D OrthogonalMatrixSplitting : Type) := {k : D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def paired_compatibility_data (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def map_bilinear_expression (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma compatibility_map_bijective : (Sum.elim Subtype.val (Sum.elim paired_compatibility_data map_bilinear_expression) :
    finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting → D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ => ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [paired_compatibility_data, map_bilinear_expression] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def ope_100 : Bool → ArithmeticCompatibility D OrthogonalMatrixSplitting → ArithmeticCompatibility D OrthogonalMatrixSplitting
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma rename_twice_eq_self (b) (l : ArithmeticCompatibility D OrthogonalMatrixSplitting) : ope_100 b (ope_100 b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma operator_mul_of_splitting (b) (l : OrthogonalMatrixSplitting) : ope_100 (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
def pair_index_transform (b b' : Bool) (k : finite_pair_index_1 D OrthogonalMatrixSplitting) : finite_pair_index_1 D OrthogonalMatrixSplitting := ⟨(k.1.1, ope_100 b k.1.2.1, ope_100 b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma compatibility_map_apply (b : Bool) (b' : D → Bool) :
    Function.Involutive fun k : finite_pair_index_1 D OrthogonalMatrixSplitting => pair_index_transform b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [pair_index_transform])
def exists_product_coeff_of_bounded_degree (π : D → Equiv.Perm X) : ArithmeticCompatibility D OrthogonalMatrixSplitting → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def admissible_polynomial_family_estimate (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : Fin 4 → ArithmeticCompatibility D OrthogonalMatrixSplitting := ![(paired_compatibility_data g).2.1, (map_bilinear_expression g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def exists_generic_point_of_prime (π : D → Equiv.Perm X) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def abs_sum_le_of_forall_le (π : D → Equiv.Perm X) : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (exists_product_coeff_of_bounded_degree π k.1.2.2 * π k.1.1) (exists_product_coeff_of_bounded_degree π k.1.2.1))
    fun g b => π (cond b g.2.1 g.1)

end
end FiniteCombinatorics_1
