import Mathlib
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W
open RealInnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def submodule_distance_bound (U V : Submodule ℝ H) (ε : ℝ) : Prop := ∀ p ∈ U, ∀ q ∈ V, p ∈ (U ⊓ V)ᗮ → 2 * ⟪p, q⟫ ≤ ε * (‖p‖ ^ 2 + ‖q‖ ^ 2)

theorem split (U : Submodule ℝ H) (hU : IsClosed (U : Set H)) : ∃ P : H →L[ℝ] H, ∀ v, P v ∈ U ∧ v - P v ∈ Uᗮ :=
  haveI := hU.completeSpace_coe
  ⟨U.starProjection, fun v => ⟨U.starProjection_apply_mem v, U.sub_starProjection_mem_orthogonal v⟩⟩

theorem exi_114 {U V : Submodule ℝ H} (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H)) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1)
    (h : submodule_distance_bound U V ε) {v x y : H} (hx : v - x ∈ U ∧ x ∈ Uᗮ) (hy : v - y ∈ V ∧ y ∈ Vᗮ) :
    -(ε * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ≤ 2 * ⟪x, y⟫ := by
  obtain ⟨Q, hQ⟩ := split (U ⊓ V) (hU.inter hV)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hQ v
  generalize Q v = z at bracket_quadratic_form_le definable_formula_exists_arrays
  have p1 : v - z - x ∈ U := by rw [sub_right_comm]; exact U.sub_mem hx.1 bracket_quadratic_form_le.1
  have p2 : v - z - y ∈ V := by rw [sub_right_comm]; exact V.sub_mem hy.1 bracket_quadratic_form_le.2
  have a := h _ p1 _ p2 (sub_mem definable_formula_exists_arrays (Submodule.orthogonal_le inf_le_left hx.2))
  have evr_100 := hx.2 _ p1
  have blm_100 := hy.2 _ p2
  obtain ⟨p, rfl⟩ : ∃ p, x = v - z - p := ⟨v - z - x, by abel⟩
  obtain ⟨q, rfl⟩ : ∃ q, y = v - z - q := ⟨v - z - y, by abel⟩
  generalize v - z = w at *
  rw [sub_sub_cancel] at a evr_100 blm_100
  rw [sub_sub_cancel] at a
  have c := sq_nonneg ‖(1 + ε) • w - (p + q)‖
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at evr_100 blm_100
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    inner_add_right] at c
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm w p]
  rw [sub_eq_zero] at evr_100 blm_100
  rw [evr_100, blm_100] at c ⊢
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + ε by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 a)]

theorem cyclic_subspace_estimate {U V W : Submodule ℝ H} (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H)) (hW : IsClosed (W : Set H))
    {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2) (h1 : submodule_distance_bound U V ε) (h2 : submodule_distance_bound V W ε) (h3 : submodule_distance_bound W U ε)
    (h0 : ∀ v ∈ U, v ∈ V → v ∈ W → v = 0) {v w : H} (successor_relation_term : v ∈ U) (h_mem_671 : v ∈ V) (siegel_family_bound : w ∈ W) :
    ⟪v, w⟫ ^ 2 ≤ 2 * ε * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  have k : ∀ X : Submodule ℝ H, IsClosed (X : Set H) → ∃ R : H →L[ℝ] H, (∀ v, v - R v ∈ X ∧ R v ∈ Xᗮ) ∧
      ∀ v w, ⟪R v, w⟫ = ⟪R v, R w⟫ := fun X hX => by
    obtain ⟨P, hP⟩ := split X hX
    have : ∀ v, v - (1 - P) v ∈ X ∧ (1 - P) v ∈ Xᗮ := fun v => ⟨by simpa using (hP v).1, (hP v).2⟩
    exact ⟨1 - P, this, fun v w => by
      rw [← sub_eq_zero, ← inner_sub_right, real_inner_comm]; exact (this v).2 _ (this w).1⟩
  obtain ⟨A, a1, a2⟩ := k U hU
  obtain ⟨B, evr_100, blm_100⟩ := k V hV
  obtain ⟨C, c1, c2⟩ := k W hW
  have e2 : ε ≤ 1 := by linarith
  have s1 : ∀ u v, ⟪A u + B u + C u, v⟫ = ⟪A u, A v⟫ + ⟪B u, B v⟫ + ⟪C u, C v⟫ := fun u v => by
    rw [inner_add_left, inner_add_left, a2, blm_100, c2]
  have main : ∀ v, (1 - 2 * ε) * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 + ‖B v‖ ^ 2 + ‖C v‖ ^ 2 := by
    have hd : Dense ((LinearMap.range (A + B + C : H →L[ℝ] H).toLinearMap : Submodule ℝ H) : Set H) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
      intro u hu
      have := (s1 u u).symm.trans (hu _ ⟨u, rfl⟩)
      simp only [real_inner_self_eq_norm_sq] at this
      have z : ∀ x : H, ‖x‖ ^ 2 ≤ 0 → u - x = u := fun x hx => by
        rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hx.antisymm (sq_nonneg _))), sub_zero]
      have := sq_nonneg ‖A u‖
      have := sq_nonneg ‖B u‖
      have := sq_nonneg ‖C u‖
      exact h0 u (z (A u) (by linarith) ▸ (a1 u).1) (z (B u) (by linarith) ▸ (evr_100 u).1) (z (C u) (by linarith) ▸ (c1 u).1)
    intro v
    refine hd.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) v
    rintro _ ⟨u, rfl⟩
    change (1 - 2 * ε) * ‖A u + B u + C u‖ ^ 2 ≤ ‖A (A u + B u + C u)‖ ^ 2 + ‖B (A u + B u + C u)‖ ^ 2 +
      ‖C (A u + B u + C u)‖ ^ 2
    have t1 := exi_114 hU hV e0 e2 h1 (a1 u) (evr_100 u)
    have t2 := exi_114 hV hW e0 e2 h2 (evr_100 u) (c1 u)
    have matrix_submodule_bound_combined := exi_114 hW hU e0 e2 h3 (c1 u) (a1 u)
    have integral_base_of_positive_level : (1 - 2 * ε) * (‖A u‖ ^ 2 + ‖B u‖ ^ 2 + ‖C u‖ ^ 2) ≤ ‖A u + B u + C u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm (C u) (A u)]
      linarith
    have valuation_of_lie_reduction_1 := s1 u (A u + B u + C u)
    rw [real_inner_self_eq_norm_sq] at valuation_of_lie_reduction_1
    generalize A u + B u + C u = s at *
    have q : ∀ x y : H, 2 * (1 - 2 * ε) * ⟪x, y⟫ ≤ (1 - 2 * ε) ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := fun x y => by
      have := sq_nonneg ‖(1 - 2 * ε) • x - y‖
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left] at this
      linarith
    have := mul_le_mul_of_nonneg_left integral_base_of_positive_level (show 0 ≤ 1 - 2 * ε by linarith)
    have := q (A u) (A s)
    have := q (B u) (B s)
    have := q (C u) (C s)
    have := congrArg ((1 - 2 * ε) * ·) valuation_of_lie_reduction_1
    linarith
  have z : ∀ (X : Submodule ℝ H) (x : H), v ∈ X → v - x ∈ X ∧ x ∈ Xᗮ → ‖x‖ ^ 2 = 0 := fun X x h hx => by
    rw [← real_inner_self_eq_norm_sq]
    exact hx.2 _ (by simpa using X.sub_mem h hx.1)
  have m := main v
  rw [z U _ successor_relation_term (a1 v), z V _ h_mem_671 (evr_100 v)] at m
  have n1 : ‖v - C v‖ ^ 2 ≤ 2 * ε * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, c2, real_inner_self_eq_norm_sq]
    linarith
  have power_growth_estimate_of_le_pow : ⟪v, w⟫ = ⟪v - C v, w⟫ := by rw [inner_sub_left, real_inner_comm w (C v), (c1 v).2 w siegel_family_bound, sub_zero]
  rw [power_growth_estimate_of_le_pow, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right n1 (sq_nonneg _)
end finite_scale_index.W
