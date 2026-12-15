import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem intermediate_field_polynomial_criterion_3 : intermediate_polynomial_independence := by
  intro h_loc_22189 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_on_closed_ball_of_frequently ρ e M H h_loc_23078 hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (h_loc_22189 L Ω K t x ht hx W G _ _).1 nonvanishing_on_closed_ball_of_frequently.span hw
      have h1 := (nonvanishing_on_closed_ball_of_frequently.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (vanishing_iff_exists_bounded_section.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound (M ⟨n, hn⟩) V
        obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := h_loc_23078 V hV _ u hu
        rw [map_one, vanishing_bound_sub, one_le_div₀ (homogeneous_vanishing_bound_pos _ V), ← general_position_iff.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact mem_iff_mem_homogeneous_span.mp tez_100⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [analytic_tensor_entry] at hj
        · simp [twm_100 j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem intermediate_field_polynomial_bound : intermediate_polynomial_bound_5 := by
  intro h_loc_20711 formHeight_1 h_loc_19659 h_loc_5865 h_loc_22189 h_arg_330 h_le_1259 h_loc_5310 h_loc_2605 h_loc_5159 h_arg_8659 polynomial_degree_bound_of_dimension_and_order h_loc_22129 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS h_loc_23078 hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := formHeight_1 L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := h_loc_5865 ρ
  obtain ⟨ist_101, ite_101⟩ := h_arg_330 L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, nonvanishing_on_closed_ball_of_frequently⟩ := h_le_1259 L Ω K t x ht hx B hB W G D (ite_101 (ist_101.mp hS))
  obtain ⟨s1, s2⟩ := h_loc_2605 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently ρ o e M ho (ist_101.mp hS)
  rw [← s2, ← s1.right hB]
  refine h_loc_20711 K W (is_metric_interpolant K) ⟨B, exi_113 K t, H, EffectiveForm_1 L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    h_loc_19659 L Ω K t x ht hx B hB, effective_zero, fun _ _ => effective_form_add, fun _ _ h => effective_form_smul h, fun E h => ⟨bracket_eq_zero_of_fixed E h, hH E h⟩,
    ⟨hp, (hH _ lie_bracket_matrix_intertwine).trans_eq (hB.symm _ _)⟩, nonvanishing_on_closed_ball_of_frequently.bot, fun A A' h hr => ?_,
    (h_loc_5159 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    h_loc_22129 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently hT, hPos L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently ρ e' M' H h_loc_23078 hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold exi_111 at hr; linarith
      exact_mod_cast this
    obtain ⟨w, tez_100, twm_100⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => twm_100 ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr tez_100)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (h_loc_22189 L Ω K t x ht hx W G A w).1 nonvanishing_on_closed_ball_of_frequently.span twm_100
    obtain ⟨a1, a2⟩ := nonvanishing_on_closed_ball_of_frequently.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_loc_5310 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently A A' h
    have r1 : ∀ C, exi_111 A (j C) = finrank K C := fun C => by rw [exi_111, (a3 C).2.2]; push_cast; ring
    have r2 : exi_111 A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := h_arg_8659 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_loc_5310 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently ⊥ Q bot_le
    simp only [nonvanishing_on_closed_ball_of_frequently.bot.1, nonvanishing_on_closed_ball_of_frequently.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, evr_100, blm_100⟩ := polynomial_degree_bound_of_dimension_and_order L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (evr_100 i)⟩, by simpa only [a2] using blm_100⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
