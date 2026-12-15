module

public import P.FieldBoundCondition_M13033

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open NumberField Module w_arith.V.EffectiveForm_1

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono he hb, hz⟩

private lemma one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma pair_height_nonneg (P : AbcStatement_1.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.projective_height_1 y := by
  unfold AbcStatement_1.Pair.projective_height_1
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma monotone_finite_bound (h : exists_passing_height_index_test) : Monotone (degree_bound_of_bombieri_lang_height_condition h) := by
  intro a b hab
  unfold degree_bound_of_bombieri_lang_height_condition
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma finite_field_family_bound_mono {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : bombieri_lang_bound_2 G) :
    bombieri_lang_bound_2 G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, blo_104, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, blo_104.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => exceptional_mono_1 (hG g) (hx i),
    fun i => effective_form_bound_mono (hG g) (hρ i), effective_form_bound_mono (hG g) hinv⟩

private lemma intermediate_field_bound_mono_1 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : bombieri_lang_growth G) : bombieri_lang_growth G' := by
  unfold bombieri_lang_growth at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf h_loc_15676 F x hx hxb with h1 | h1
  · exact Or.inl (exceptional_mono_1 (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (one_add_log_abs_discr_nonneg F)

private lemma bombieri_lang_height_condition_mono {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 G) : NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 G' := by
  unfold NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 NumberFieldProjectiveHeights.uniform_height_error_bound at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (exceptional_mono_1 (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (pair_height_nonneg P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (one_add_log_abs_discr_nonneg F)

theorem number_field_multivariate_criterion_2 : field_bound_condition_1 := by
  intro nonvanishing_on_closed_ball_of_frequently hcp aev_102 h_arg_3510 h_arg_9000 h_arg_1594 h_arg_11822 h_arg_4257 hsmooth h_arg_5520 h_ne_zero_1281 h_loc_16134 trace_bound_of_entry_bounds has_deriv_at_radial_eval
    complex_function_pairing hreg h_arg_13366 h_loc_23921 hjc hwe h_monic_17 h_loc_12464
  refine ⟨h_arg_9000 nonvanishing_on_closed_ball_of_frequently (h_arg_3510 h_ne_zero_1281), fun h => ?_⟩
  obtain ⟨h_arg_347, -, h_arg_13379⟩ := hwe
  obtain ⟨-, -, h_arg_13606, -, -, -, -, -, h_loc_4901, -, -⟩ := h_loc_23921 _ h_arg_347
  have h_le_1649 : ∀ b, EffectiveHeightBounds.field_computation_bound_1 b ≤ NumberFieldProjectiveHeights.weierstrass_scale b := fun b => by
    have := h_loc_4901 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => NumberFieldProjectiveHeights.weierstrass_scale b + degree_bound_of_bombieri_lang_height_condition h b
  have h_loc_21843 : Num_100 G₀ := ⟨fun a b hab => add_le_add (h_arg_13606.1 hab) (monotone_finite_bound h hab),
    fun b => (h_arg_13606.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, h_loc_11490, -, -, -, hlift, h_loc_18270, -, -⟩ := h_loc_23921 G₀ h_loc_21843
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := h_loc_11490 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have h_le_218 : ∀ j, 1 ≤ j → Pol_100.EquivariantRadialContraction G₀^[j] := fun j hj =>
    (h_arg_13379 _ fun b => (h_le_1649 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).stable_lift_resolution_of_section_frames.1
  have h_loc_9803 : Pol_100.EquivariantRadialContraction G₀ :=
    (h_arg_13379 _ fun b => (h_le_1649 b).trans (Nat.le_add_right _ _)).stable_lift_resolution_of_section_frames.1
  have h_loc_22713 : Lift G₀ G₀^[99] := ⟨h_loc_21843, fun _ => le_rfl⟩
  have h_loc_22434 : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have h_loc_7201 : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : bombieri_lang_bound_2 G₀^[99 ^ 2] :=
    h_arg_4257 h_loc_16134 nonvanishing_on_closed_ball_of_frequently h _ _ h_loc_22434 (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (h_le_218 99 (by norm_num)) (h_monic_17 _ _ h_loc_22713 h_loc_9803) (h_arg_11822 _ _ h_loc_22713)
      (h_arg_1594 nonvanishing_on_closed_ball_of_frequently _ _ h_loc_22713)
  have hlv : NumberFieldProjectiveHeights.bombieri_lang_height_condition_5 G₀^[99 ^ 2] :=
    bombieri_lang_height_condition_mono (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) h_loc_12464.2.2.1
  have hbl : bombieri_lang_growth G₀^[99 ^ 3] :=
    h_arg_5520 trace_bound_of_entry_bounds has_deriv_at_radial_eval complex_function_pairing hsmooth hreg h_arg_13366 _ _ h_loc_7201 (h_le_218 _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp h_loc_12464.1 (aev_102 hcp h)
  exact ⟨hjc G₀ hcomp, finite_field_family_bound_mono (fun b => h_loc_18270 2 (by norm_num) b) hres,
    intermediate_field_bound_mono_1 (fun b => h_loc_18270 3 (by norm_num) b) hbl⟩

end w_arith.V.SchemeSetting_1
