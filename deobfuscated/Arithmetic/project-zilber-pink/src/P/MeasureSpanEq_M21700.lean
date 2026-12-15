module

public import P.LogQuadraticBound_M09312
public import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Ari_102.FinitePrimeBounds_1
open Closed_1 valuation_descent

variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem relative_measure_ne_top_1 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.exists_group_factorization φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_pow_ne_top ho hφ) (T.rel_antitone_right_1 S le_sup_right)

theorem relative_factorization_triangle (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.exists_group_factorization φ Z) ≤ T.rel X (T.exists_group_factorization φ Y) + T.rel Y (T.exists_group_factorization φ Z) :=
  (T.rel_triangle_1 X (T.exists_group_factorization φ Y) _).trans_eq <| by
    rw [show T.exists_group_factorization φ Y = _ ⊔ Y from sup_comm Y _, T.rel_sup_left_of_le (C := T.exists_group_factorization φ Z) le_sup_right]

theorem rel_le_add_rel_sup (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.rel_triangle_1 B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.relative_measure_submodular S S' X)))).trans_eq (add_comm _ _)

private theorem rel_inf_le_add_1 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.rel_triangle_1 X (X ⊓ Y) _).trans
    (add_le_add (T.rel_inf_right X Y).le (inf_comm Y Y' ▸ T.rel_inf_le_2 X Y' Y))

private theorem measure_span_eq (h : T.PrincipalPartBasis S) (hφ : 0 ≤ φ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.exi_111 S) :=
  (rel_shift_eq h hφ).trans (principal_part_measure_formula h hφ)

private theorem scaled_minor_nonneg (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.exi_111 S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem rel_inf_image_le (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B)
    (rk : T.exi_111 B + T.exi_111 (S ⊓ S') = T.exi_111 S + T.exi_111 S') (hφ : 0 ≤ φ) :
    T.rel (T.exists_group_factorization φ S ⊓ T.exists_group_factorization φ S') (T.exists_group_factorization φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold Closed_1.exists_group_factorization
  have hW := T.rel_add (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.rel_sup_add_rel_inf (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.rel_sup_right_1, T.rel_sup_right_1, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.rel_sup_right_1, hW, T.rel_sup_right_1] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨rel_pow_ne_top (sup_le h.2.1 h'.2.1) hφ, rel_pow_ne_top (h.log_quadratic_bound h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, measure_span_eq h hφ, measure_span_eq h' hφ,
    ← ENNReal.ofReal_add (scaled_minor_nonneg hφ _) (scaled_minor_nonneg hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (scaled_minor_nonneg hφ _) (scaled_minor_nonneg hφ _), ← measure_span_eq hB hφ,
    ← measure_span_eq (h.log_quadratic_bound h') hφ]
  exact (add_le_add (T.rel_triangle_1 B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem relative_factorization_inf_le (h : T.PrincipalPartBasis S) (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B)
    (rk : T.exi_111 B + T.exi_111 (S ⊓ S') = T.exi_111 S + T.exi_111 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.exists_group_factorization φ (S ⊓ S')) ≤
      T.rel X (T.exists_group_factorization φ S) + T.rel X (T.exists_group_factorization φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle_1 X (T.exists_group_factorization φ S ⊓ T.exists_group_factorization φ S') _).trans
    (add_le_add (rel_inf_le_add_1 _ _ _) (rel_inf_image_le h h' hB rk hφ))

theorem relative_factorization_sup_bound (h' : T.PrincipalPartBasis S') (hB : T.PrincipalPartBasis B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.exi_111 B - T.exi_111 S')) ≤ T.rel S (T.exists_group_factorization φ S') + T.rel B (S ⊔ S') := by
  have e := relative_add_of_le le φ
  rw [measure_span_eq hB hφ, measure_span_eq h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (scaled_minor_nonneg hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.rel_triangle_1 B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.rel_sup_left_of_le (C := T.exists_group_factorization φ S') le_sup_left, add_comm]

end Ari_102.FinitePrimeBounds_1
