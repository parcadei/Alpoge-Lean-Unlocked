import P.AnalyticLocalSection_M70967

noncomputable section

namespace w_arith.SearchHeights_1

open NumberField Module Height V.SchemeSetting_1

namespace bombieri_lang_height_of_auxiliary_conditions

theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem log_height_le_normalized_cons {F : Type} [Field F] [NumberField F] {N : ℕ} (y : Fin N → F) (t : F) {b : Fin N}
    (hb : y b ≠ 0) : logHeight y ≤ logHeight (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) := by
  rw [← logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have e : (y b)⁻¹ • y = (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) ∘ fun j => j.succ.succ := by
    funext j
    simp
  rw [e]
  exact logHeight_comp_le _ _

end bombieri_lang_height_of_auxiliary_conditions

open bombieri_lang_height_of_auxiliary_conditions in
theorem admissibility_condition_holds : bombieri_lang_height_of_auxiliary_conditions := by
  intro _ h_loc_24591 hDL h_mem_1944 hS h_loc_23519 hPG
  obtain ⟨E, hE, h_arg_12397⟩ := uniform_padic_analytic_section hDL h_mem_1944
  obtain ⟨c, hc, P, hP, hPs⟩ := hS
  let Q : ((ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ) × (List ℕ × ℕ) → Prop := fun q =>
    ∀ b < q.1.1.1, P ((q.1.1.1 + 1, E (q.1.1, b)), q.2.1.getD b 0) ∧ c (q.2.1.getD b 0) q.1.2 ≤ q.2.2
  have hgd : Computable fun r : (((ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      r.1.2.1.getD r.2 0 :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have h_loc_9650 : Computable fun r : (((ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) :=
    ((Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (hE.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).pair hgd
  have hQ : REPred Q :=
    h_loc_24591.primitive_recursive_bound_eq (P := fun r : (((ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      P ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) ∧ c (r.1.2.1.getD r.2 0) r.1.1.2 ≤ r.1.2.2)
      (n := fun q => q.1.1.1) (h_loc_24591.and (h_loc_24591.comp hP h_loc_9650) (ComputablePred.to_re (computable_pred_nat_le
        (hc.comp hgd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  obtain ⟨g, hg, h_loc_7537⟩ := h_loc_24591.choice hQ
  refine ⟨fun a => (g a).map Prod.snd, hg.map (Computable.snd.comp Computable.snd), ?_⟩
  intro N w G H θ hw hθ hG hH hyp d
  have hgen : ∀ b < N, ∃ s, P ((N + 1, E ((N, w, G, H), b)), s) := fun b hb =>
    (hPs (N + 1) (E ((N, w, G, H), b))).2 fun x hx =>
      homogeneous_zero_set_computability h_loc_23519 hPG hDL h_mem_1944 hw hθ hG hH hyp hb ((h_arg_12397 _ x).mpr hx)
  choose s hs using fun b : Fin N => hgen b b.2
  have hex : Q (((N, w, G, H), d), (List.ofFn s, ∑ b : Fin N, c (s b) d)) := by
    intro b hb
    dsimp only
    have e : (List.ofFn s).getD b 0 = s ⟨b, hb⟩ := by simp [List.getD_eq_getElem?_getD, hb]
    rw [e]
    exact ⟨hs ⟨b, hb⟩, Finset.single_le_sum (f := fun b => c (s b) d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)⟩
  have hdom : (g ((N, w, G, H), d)).Dom := (h_loc_7537 _).2 ⟨_, hex⟩
  have hp := Part.get_mem hdom
  set p := (g ((N, w, G, H), d)).get hdom
  have hQp := (h_loc_7537 _).1 p hp
  refine ⟨p.2, Part.mem_map Prod.snd hp, ?_⟩
  intro F _ _ t hd ht y hy
  obtain ⟨h_loc_24887, h_loc_3987⟩ := hy
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (one_add_log_abs_discr_nonneg F)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨hPb, hcb⟩ := hQp b b.2
  obtain ⟨σ, hσ⟩ := algebraic_coordinate_bound (F := F) (t := t) (θ := θ) hw (by rw [aeval_constant_tuple]; exact ht) (by rw [aeval_constant_tuple]; exact hθ)
  set y' : Fin (N + 1) → F := Fin.cons t ((y b)⁻¹ • y) with hy'
  set zc : Fin N → ℂ := (σ (y b))⁻¹ • (σ ∘ y) with bounded_integral_weighted_coeff
  let x : ℕ → ℂ := fun i => if h : i < N + 1 then σ (y' ⟨i, h⟩) else 0
  have hx0 : x 0 = σ t := by simp [x, y']
  have hxs : ∀ j : Fin N, x (j + 1) = zc j := fun j => by
    have hj : (j : ℕ) + 1 < N + 1 := by omega
    simp only [x, hj, ↓reduceDIte]
    show σ (y' j.succ) = _
    simp [y', zc, map_inv₀]
  have trace_bound_of_entry_bounds : trunc N x = field_range_le_of_ratios_generate θ zc := by
    rw [trunc_eq_head_tail, hx0, hσ]
    congr 1
    funext j
    exact hxs j
  have is_unit_of_matrix_base_change : ∀ e : Sea_100, e.val (field_range_le_of_ratios_generate θ (σ ∘ y)) = σ (e.val (field_range_le_of_ratios_generate t y)) := fun e => by
    rw [val_map_ring_hom]
    congr 1
    funext i
    rw [Function.comp_apply, map_head_tail _ (map_zero σ), hσ]
  have h_loc_9138 : σ (y b) ≠ 0 := (map_ne_zero σ).mpr hb
  have h_ne_zero_35 : σ ∘ y = σ (y b) • zc := by
    funext j
    simp only [bounded_integral_weighted_coeff, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h_loc_9138, one_mul]
  have h_loc_9730 : zc ∈ zerosOf_1 θ N G := hG _ _ fun e he => by
    show e.val (field_range_le_of_ratios_generate θ (σ ∘ y)) = 0
    rw [is_unit_of_matrix_base_change, show e.val (field_range_le_of_ratios_generate t y) = 0 from h_loc_24887 e he, map_zero]
  have h_mem_2001 : ∃ e ∈ H, e.val (field_range_le_of_ratios_generate θ zc) ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hH (σ (y b)) zc h
    rw [← h_ne_zero_35] at h'
    exact h_loc_3987 fun e he => (map_eq_zero σ).mp ((is_unit_of_matrix_base_change e).symm.trans (h' e he))
  have hx : AnalyticLocalSection ((N, w, G, H), b) x := by
    show (w.val fun _ => x 0) = 0 ∧ (∀ e ∈ G, e.val (trunc N x) = 0) ∧ (∃ e ∈ H, e.val (trunc N x) ≠ 0) ∧
      x (b + 1) = 1
    rw [trace_bound_of_entry_bounds, hx0, hσ, hxs b]
    exact ⟨hθ, h_loc_9730, h_mem_2001, by simp [zc, h_loc_9138]⟩
  have hei_109 := (hPs (N + 1) (E ((N, w, G, H), b))).1 _ hPb x ((h_arg_12397 _ x).mp hx) F σ y'
    fun j => by simp only [x, j.2, ↓reduceDIte, Fin.eta]
  rw [hd] at hei_109
  calc logHeight y ≤ logHeight (Fin.cons 1 y' : Fin (N + 1 + 1) → F) := log_height_le_normalized_cons y t hb
    _ ≤ _ := hei_109
    _ ≤ p.2 * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (one_add_log_abs_discr_nonneg F)

end w_arith.SearchHeights_1
