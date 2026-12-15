import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace w_arith.dyadic_derivation_condition.FieldGenerators_1

open Polynomial

private theorem aeval_eq_leading_coeff_mul_roots_prod {E L : Type} [Field E] [IsAlgClosed E] [Field L]
    [Algebra E L] (p : E[X]) (t : L) :
    aeval t p = algebraMap E L p.leadingCoeff * (p.roots.map fun a => t - algebraMap E L a).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
  simp [map_multiset_prod, Multiset.map_map]

theorem exists_upper_triangular_factor (E L : Type) [Field E] [IsAlgClosed E] [Field L] [Algebra E L] (t z : L)
    (hz : z ∈ IntermediateField.adjoin E {t}) (h_loc_8439 : z ≠ 0) :
    ∃ (c : E) (P Q : Multiset E), c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) z).1 hz
  have hp : p ≠ 0 := by rintro rfl; simp at h_loc_8439
  have hq : q ≠ 0 := by rintro rfl; simp at h_loc_8439
  refine ⟨p.leadingCoeff / q.leadingCoeff, p.roots, q.roots,
    div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq), ?_⟩
  rw [aeval_eq_leading_coeff_mul_roots_prod, aeval_eq_leading_coeff_mul_roots_prod, map_div₀]
  ring

end w_arith.dyadic_derivation_condition.FieldGenerators_1
