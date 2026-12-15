module
public import P.IntermediateNumberFieldCondition_M46962

public section

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

open NumberField Module

namespace InfinitePlaceSeminorms

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma infinite_place_seminorm_zero (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma seminorm_neg (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  rw [← neg_one_smul K s, N.smul, InfinitePlace.coe_apply, AbsoluteValue.map_neg,
    AbsoluteValue.map_one, one_mul]

private lemma infinite_place_seminorm_nonneg (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, infinite_place_seminorm_zero, seminorm_neg] at h
  linarith

private lemma place_norm_sum_le_1 (N : InfinitePlaceSeminorms K E) (w : InfinitePlace K) {α : Type*}
    (t : Finset α) (f : α → E) : N.toFun w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.toFun w (f i) :=
  Finset.le_sum_of_subadditive (N.toFun w) (N.infinite_place_seminorm_zero w).le (N.add_le w) t f

end InfinitePlaceSeminorms

theorem absolute_value_submodule_tests : subfield_embedding_condition := by
  intro K _ _ E _ _ N ι _ b N' b' h_loc_24045 lam δ C' C'' hN' hb' h_lt_96 homogeneous_pred hC' hC'' h_loc_16134 hδ hsize
    w s
  have hq : (Submodule.span K {b none}).mkQ s = ∑ a, b.repr s (some a) • b' a := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum, Fintype.sum_option, map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero,
      zero_add]
    simp only [map_smul, hb']
  have h_loc_18213 : ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / h_loc_24045 a := by
    intro a
    have h := b'.repr_sum_self (fun a => b.repr s (some a))
    rw [← hq] at h
    rw [← congrFun h a]
    exact (h_loc_16134 a w _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN' w s) hC') (h_lt_96 a).le)
  refine ⟨?_, h_loc_18213⟩
  have hc : b.repr s none • b none = s - ∑ a, b.repr s (some a) • b (some a) := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]
  have h_loc_5629 : ∀ a, N.toFun w (b.repr s (some a) • b (some a)) ≤ C' * C'' * N.toFun w s := by
    intro a
    rw [N.smul]
    calc w (b.repr s (some a)) * N.toFun w (b (some a))
        ≤ C' * N.toFun w s / h_loc_24045 a * (C'' * h_loc_24045 a) :=
          mul_le_mul (h_loc_18213 a) (hsize a w) (N.infinite_place_seminorm_nonneg w _)
            (div_nonneg (mul_nonneg hC' (N.infinite_place_seminorm_nonneg w s)) (h_lt_96 a).le)
      _ = C' * C'' * N.toFun w s := by field_simp [(h_lt_96 a).ne']
  have hlo_102 : w (b.repr s none) * N.toFun w (b none) ≤
      (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
    rw [← N.smul, hc, sub_eq_add_neg]
    calc N.toFun w (s + -∑ a, b.repr s (some a) • b (some a))
        ≤ N.toFun w s + ∑ a, N.toFun w (b.repr s (some a) • b (some a)) := by
          refine (N.add_le w _ _).trans ?_
          gcongr
          rw [N.seminorm_neg]
          exact N.place_norm_sum_le_1 w _ _
      _ ≤ N.toFun w s + ∑ _a : ι, C' * C'' * N.toFun w s := by
          gcongr with a
          exact h_loc_5629 a
      _ = (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have analytic_polynomial_condition_of_special_linear := N.infinite_place_seminorm_nonneg w (b none)
  have h_lt_109 : 0 < δ := by
    by_contra h
    have : δ * N.toFun w (b none) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) analytic_polynomial_condition_of_special_linear
    linarith [hδ w]
  rw [le_div_iff₀ homogeneous_pred]
  calc w (b.repr s none) * lam ≤ w (b.repr s none) * (δ * N.toFun w (b none)) :=
        mul_le_mul_of_nonneg_left (hδ w) (by positivity)
    _ = δ * (w (b.repr s none) * N.toFun w (b none)) := by ring
    _ ≤ δ * ((1 + Fintype.card ι * C' * C'') * N.toFun w s) :=
        mul_le_mul_of_nonneg_left hlo_102 h_lt_109.le
    _ = δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s := by ring

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
