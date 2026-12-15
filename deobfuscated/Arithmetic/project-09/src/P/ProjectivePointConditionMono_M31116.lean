import P.ExistsUniversalChartOverlap_M42243

namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open MvPolynomial NumberFieldPolynomials_2

namespace polynomial_evaluation_of_dual_extension

theorem projective_point_condition_mono_1 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : projective_point_field_condition β m G) : projective_point_field_condition β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem dual_action_outside_support {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : RationalShadowApproximation β x n} {v : τ → τ → F} (wed_100 : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(wed_100 s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(wed_100 s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end polynomial_evaluation_of_dual_extension

open polynomial_evaluation_of_dual_extension in
theorem number_field_polynomial_property_6 : polynomial_evaluation_of_dual_extension := by
  intro hAdd h_loc_22093 τ F _ _ _ _ β x N E S v H wed_100 hH hHs hme_109 hx
  obtain ⟨H', s, hs, h_mem_558, h_arg_69, hx', hd, hbase⟩ := h_loc_22093 τ F β x E H hH hHs hx
  have h_loc_15195 : s ∉ S.D := hme_109 s hs
  refine ⟨s, h_loc_15195, hAdd τ F β x N _ S v H' s wed_100 (Nat.le_add_right _ _) (projective_point_condition_mono_1 (Nat.le_add_left _ _) h_arg_69) hx'
    h_loc_15195 ?_ hbase⟩
  rw [dual_action_outside_support wed_100 h_loc_15195 fun l hl => hme_109 l (h_mem_558 hl)]
  exact hd

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
