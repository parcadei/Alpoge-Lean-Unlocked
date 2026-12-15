module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma local_point_height_neg (P : W.toAffine.Point) :
    local_point_height v W (-P) = local_point_height v W P := by
  simp only [local_point_height, Affine.Point.xRep_neg]

private lemma local_point_height_eq_one (hW : absolute_value_weierstrass_curve_condition v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : local_point_height v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [local_point_height, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma local_point_relation_symm {P Q : W.toAffine.Point} (h : local_point_pair_condition v W P Q) :
    local_point_pair_condition v W Q P := by
  unfold local_point_pair_condition at h ⊢
  rw [add_comm, ← neg_sub, local_point_height_neg, min_comm, max_comm (local_point_height v W Q), mul_comm]
  exact h

open Classical in
private lemma one_le_val_x_of_height_one (h_loc_7467 : local_point_pair_of_x_bounds) (wed_100 : IsNonarchimedean v)
    (hW : absolute_value_weierstrass_curve_condition v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : local_point_height v W (Q + R) = 1 ∨ local_point_height v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have h_loc_11455 := h_loc_7467 K v W wed_100 hW Q R hQ hlt
  have h_loc_3705 := local_point_height_eq_one hW hQ
  obtain ⟨-, -, -, h_loc_24234, h_arg_13558⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_arg_13558
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have h_loc_5812 : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : local_point_height v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have h_loc_1626 : √(v W.b₈) ≤ local_point_height v W R := le_max_right _ _
  have h_le_4907 : 0 < local_point_height v W R := hr0.trans_le h_loc_1626
  unfold local_point_pair_condition at h_loc_11455
  rw [h_loc_3705, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at h_loc_11455
  have hmax : max (local_point_height v W R) (v W.b₈ / local_point_height v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one h_le_4907]; nlinarith)
  have key : ∀ z ∈ ({local_point_height v W (Q + R), local_point_height v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [h_loc_11455]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem local_height_estimate_4 : weierstrass_torsion_hypothesis := by
  classical
  intro h_loc_7467 h_arg_13480 hinner K _ v W wed_100 hW P Q s t hs ht
  subst hs ht
  change local_point_pair_condition v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine one_le_val_x_of_height_one h_loc_7467 wed_100 hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, local_point_height_neg, local_point_height_eq_one hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine one_le_val_x_of_height_one h_loc_7467 wed_100 hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, local_point_height_eq_one hW hP]
    unfold local_point_pair_condition
    rw [local_point_height_eq_one hW hP, local_point_height_eq_one hW hQ, local_point_height_eq_one hW hsum,
      local_point_height_eq_one hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact h_loc_7467 K v W wed_100 hW P Q hP hQ
  · exact local_point_relation_symm (h_loc_7467 K v W wed_100 hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with h_loc_16921 | h_loc_16921
    · exact h_arg_13480 K v W wed_100 hW P Q hP h_loc_16921
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with h_le_7967 | h_le_7967
    · exact local_point_relation_symm (h_arg_13480 K v W wed_100 hW Q P hQ h_le_7967)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W wed_100 hW P Q h_loc_16921 h hP
    · exact local_point_relation_symm (hinner K v W wed_100 hW Q P h_le_7967 h hQ)

end Corollaries_1
