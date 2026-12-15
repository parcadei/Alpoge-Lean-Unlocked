import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

theorem natural_field_algebra_criterion : model_lifting_field_extension_bound := by
  intro h_loc_24243 h_ne_zero_699 h_loc_3995 h_arg_9445 L K _ _ _ _ p m ω f hX eva_108 exh_100 hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := by
    intro h
    apply eva_108
    simp [exists_branched_fibers_and_pullback, h]
  rcases m with _ | m
  · have h1 := h_ne_zero_699 L K p ω (f (Fin.succ 0)) (exh_100 _)
    have h0 := h_ne_zero_699 L K p ω (f 0) (exh_100 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (h_loc_24243 L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        gram_form_eq_quadratic_of_sum L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine h_loc_3995 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX eq_zero_of_rat_mul_integral
        (fun O hO => ⟨exh_100 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ eq_zero_of_rat_mul_integral]
      exact exh_100 i.succ O hO
    have hz := (h_arg_9445 L K p t c y hX).2 _ hind hs
    apply eva_108
    simp only [exists_branched_fibers_and_pullback, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end w_arith.uniform_bombieri_lang
