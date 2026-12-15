module

public import P.LogQuadraticBound_M09312
public import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Ari_102.FinitePrimeBounds_1
open Closed_1 valuation_descent

variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem relative_measure_ne_top_1 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.exists_group_factorization φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_pow_ne_top ho hφ) (T.rel_antitone_right_1 S le_sup_right)

theorem relative_factorization_triangle (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.exists_group_factorization φ Z) ≤ T.rel X (T.exists_group_factorization φ Y) + T.rel Y (T.exists_group_factorization φ Z) := by
  refine (T.rel_triangle_1 X (T.exists_group_factorization φ Y) _).trans_eq (congrArg _ ?_)
  rw [exists_group_factorization, sup_comm]
  exact T.rel_sup_left_of_le le_sup_right Y

theorem rel_le_add_rel_sup (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.rel_triangle_1 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.relative_measure_submodular S S' X)))

private theorem rel_inf_le_add_1 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_1 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_right, add_comm]
  exact add_le_add (T.rel_inf_le_2 X Y Y') le_rfl

private theorem measure_span_eq (h : T.PrincipalPartBasis S) (hφ : 0 ≤ φ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.exi_111 S) := by
  rw [← relation_eq_lintegral h.2.1 hφ, (nonneg_separator_eq_mul h.1 h.2.1).1 h φ hφ]

private theorem rel_100 (S : T.Sub ι) : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg

private theorem relative_index_sup_add_inf (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B)
    (rk : T.exi_111 B + T.exi_111 (S ⊓ S') = T.exi_111 S + T.exi_111 S') (hφ : 0 ≤ φ) :
    T.rel B (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) =
      T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) + T.rel S' (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (rel_100 X)
  rw [measure_span_eq h hφ, measure_span_eq h' hφ, measure_span_eq hB hφ, measure_span_eq (h.log_quadratic_bound h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem rel_inf_image_le (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B)
    (rk : T.exi_111 B + T.exi_111 (S ⊓ S') = T.exi_111 S + T.exi_111 S') (hφ : 0 ≤ φ) :
    T.rel (T.exists_group_factorization φ S ⊓ T.exists_group_factorization φ S') (T.exists_group_factorization φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := relative_add_of_le (S := T.exists_group_factorization φ S ⊓ T.exists_group_factorization φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have sym_101 := T.rel_sup_add_rel_inf (A := T.exists_group_factorization φ S) (B := T.exists_group_factorization φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, exists_group_factorization, exists_group_factorization, T.rel_sup_right_1, T.rel_sup_right_1, ← sup_sup_distrib_right, T.rel_sup_right_1,
    ← relative_index_sup_add_inf h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (rel_pow_ne_top (h.log_quadratic_bound h').2.1 hφ)] at sym_101
  have triangle := T.rel_triangle_1 B (S ⊔ S') (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))
  rw [sym_101, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (rel_pow_ne_top (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem relative_factorization_inf_le (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B)
    (rk : T.exi_111 B + T.exi_111 (S ⊓ S') = T.exi_111 S + T.exi_111 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.exists_group_factorization φ (S ⊓ S')) ≤ T.rel X (T.exists_group_factorization φ S) + T.rel X (T.exists_group_factorization φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle_1 X (T.exists_group_factorization φ S ⊓ T.exists_group_factorization φ S') _).trans
    (add_le_add (rel_inf_le_add_1 X _ _) (rel_inf_image_le h h' hB rk hφ))

theorem relative_factorization_sup_bound (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.exi_111 B - T.exi_111 S')) ≤ T.rel S (T.exists_group_factorization φ S') + T.rel B (S ⊔ S') := by
  have split := relative_add_of_le le φ
  rw [measure_span_eq hB hφ, measure_span_eq h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rel_100 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.exists_group_factorization φ S') = 0 := T.ree_100 le_sup_left
  simpa only [zero, add_zero] using rel_le_add_rel_sup B S S' (T.exists_group_factorization φ S')

end Ari_102.FinitePrimeBounds_1
