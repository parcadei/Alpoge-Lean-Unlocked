import P.InrMemRangeSumMapIff_M51076
import P.CoeffCoeffEqSumElim_M25122
import P.ScaleParametersLe_M58782

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem regular_relation_of_pderiv_ne_zero [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : Isn_100 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ} (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    Isn_100 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, fiber_eval_rename, finsum_over_fiber_eq_base_add_ite, Finset.sum_eq_single s (fun t _ ht => by simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_loc_10252 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_loc_10252 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_loc_10252])

private theorem dual_tangent_estimate (h : degree_coefficient_bounds e C) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    {T : ℕ} (hd : point_set_condition r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) → (∀ i ∉ A, projective_point_field_condition (fun _ => ()) n (G i)) →
      Isn_100 (Subtype.val : A → Z) G z → (con_101 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : con_101 e n ≤ T := (iterate_lift_ge e t _).trans hT
  have hs : n ≤ con_101 e n := iterate_lift_ge e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H ∧ exists_nearby_value_with_bounded_finset (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_loc_8439⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_nonzero_vanishing_polynomial h0
      (by simpa using mul_108 (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_loc_8439
    obtain ⟨G', h4, h5, s, abv_100⟩ := exists_vanishing_polynomial_regular h1 h2 h3
    refine ih (con_101 e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => projective_point_field_condition_mono_1 (hR b hb) hs) (fun i hi => ?_) (regular_relation_of_pderiv_ne_zero hz h5 abv_100) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact mul_108 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (projective_point_field_condition_mono_1 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact projective_point_field_condition_mono_1 (hG i (by simpa [his] using hi)) hs
  have h_le_1240 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := exists_finset_bounded_polynomials_2 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_le_1240 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, eva_108⟩ := hd ((S.filter fun H => H ≠ 0 ∧ projective_point_field_condition bal_100 (e n) H).image (exists_nearby_value_with_bounded_finset (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (specialization_total_degree_le_1 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, block_polynomial_condition.exists_nearby_value_with_bounded_finset _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_loc_8439⟩ | ⟨v, wed_100, hI⟩ := projective_coordinate_bound_3 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_loc_8439 (eva_108 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (min_115 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (wed_100 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have abv_100 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold con_101; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 abv_100) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_le_1240) h3]

theorem nonsingular_coordinate_bound (h : degree_coefficient_bounds e C) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, projective_point_field_condition Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, Isn_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, Dua_100 f (fun b => exists_nearby_value_with_bounded_finset z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (min_115 v))
    (hd : point_set_condition r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  dual_tangent_estimate h hf hμ hP hd (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end NumberFieldPolynomials_6
