import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def compare_compatible_matrix_images (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem coefficient_bound_finite_image {o : valuation_index_type (Fin 2)} (ho : index_precedes o 0 1) {m k : ℕ} (hk : k ≤ m) :
    valuation_coefficient_bound o m ((Finset.range (k + 1)).image (compare_compatible_matrix_images m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [compare_compatible_matrix_images]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : compare_compatible_matrix_images m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [compare_compatible_matrix_images]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [compare_compatible_matrix_images]; omega

theorem intermediate_field_polynomial_condition_31 : intermediate_field_polynomial_condition_94 := by
  intro h_loc_10044 h_loc_3106 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have split_variable_equiv : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [split_variable_equiv] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using h_loc_3106 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h_loc_10044 (B X X) (B X Y) (B Y Y) (B (exi_113 K t) X) (B (exi_113 K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, deformed_anticommutator, cubic_parameter_bound⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have delta_le_initial_mul_pow_two : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have lie_adjoint_matrix : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (compare_compatible_matrix_images m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : compare_compatible_matrix_images m j 0 = m - j := by simp [compare_compatible_matrix_images]
    have a1 : compare_compatible_matrix_images m j 1 = j := by simp [compare_compatible_matrix_images]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (compare_compatible_matrix_images m) := fun a b h => by simpa [compare_compatible_matrix_images] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (coefficient_bound_finite_image ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [lie_adjoint_matrix j hj, map_add, map_smul, map_smul, deformed_anticommutator, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [shifted_commutator_sandwich_eq_zero j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (mul_106.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have evr_100 : B X' X' = B X X := by rw [deformed_anticommutator, hB.symm X', deformed_anticommutator, ← mul_assoc, cubic_parameter_bound, one_mul]
    rw [lie_adjoint_matrix j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, evr_100, hB.symm X' Y, deformed_anticommutator Y,
      hB.symm Y X]
    push_cast
    ring

theorem intermediate_field_polynomial_criterion_14 : polynomial_adjoin_condition_2 := by
  intro h_loc_5865 h_loc_22189 h_loc_10633 h_loc_2605 h_loc_5159 h_cont_130 polynomial_degree_bound_of_dimension_and_order L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_on_closed_ball_of_frequently X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := h_loc_5865 2
  obtain ⟨e, he⟩ := h_loc_10633 K W (fun A w => w ∉ A ∧ B (exi_113 K t) (c ⊤ - c A) ≤
    exi_111 A ⊤ * (B (exi_113 K t) (c (A ⊔ K ∙ w) - c A) + B (exi_113 K t) X / 2)) (fun A hA =>
      ((h_loc_5159 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (h_loc_22189 L Ω K t x ht hx W G _ (e i)).1 nonvanishing_on_closed_ball_of_frequently.span (he i).1
  have hc : ProjectiveKobayashiChain L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := h_loc_2605 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(nonvanishing_on_closed_ball_of_frequently.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, nonvanishing_on_closed_ball_of_frequently.bot.1, sub_zero, s1.right hB, exi_111, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := polynomial_degree_bound_of_dimension_and_order L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h_cont_130 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ParameterIdentities L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := ParameterIdentities.pol_100 _ fun i _ => by
    simpa [nonvanishing_on_closed_ball_of_frequently.bot.1] using (nonvanishing_on_closed_ball_of_frequently.step _ _ _ (shifted_commutator_sandwich_eq_zero i)).1
  have scaled_product_le_scaled_sq : EffectiveForm_1 L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert effective_form_add (effective_form_add ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_general_position_trace_data mul_106) (effective_form_smul (q := m / 2) (by positivity) s1.symm.exists_general_position_trace_data) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (shifted_commutator_sandwich_eq_zero i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl scaled_product_le_scaled_sq
  · exact .inr (by simpa only [sub_neg_eq_add] using scaled_product_le_scaled_sq)

theorem valuation_representation_condition_holds : valuation_representation_condition := by
  intro ⟨_, hA⟩ hG h_loc_8050 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_on_closed_ball_of_frequently
  have g := h_loc_8050 L Ω K t x ht hx B hB W G D c ch nonvanishing_on_closed_ball_of_frequently
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [nonvanishing_on_closed_ball_of_frequently.span] at a
  generalize (fun p : AbsoluteValueExtensionPoint Ω x => affine_relation_bifiltration_transfer p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A eva_108 ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨weighted_subspace_height ν ⊤ + (|r| + |B (exi_113 K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (exi_113 K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (exi_113 K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hD.derivation_ratio_eq_shift ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at bracket_quadratic_form_le definable_formula_exists_arrays
  rw [A.ker_mkQ, top_inf_eq] at definable_formula_exists_arrays
  have := Submodule.Quotient.nontrivial_iff.mpr eva_108
  obtain ⟨v, -, v0, wed_100⟩ := hQ.small _ ⊤ ε bracket_quadratic_form_le top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have wei_121 : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, eva_104⟩ := hD.derivation_ratio_eq_shift ν A.mkQ (A ⊔ K ∙ w) (bounded_subspace_mono hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, weighted_subspace_height_congr (ν' := fun b => exists_factor_cyclic_quotient (ν b) A.mkQ ⊤) fun b z hz => by
    unfold exists_factor_cyclic_quotient
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ bracket_quadratic_form_le trivial v0).2] at eva_104
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = exi_111 A ⊤ := by
    rw [exi_111, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have tendsto_inv_pow_at_top_zero : 0 < exi_111 A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem wei_121).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => wei_121 (by simp [h]))] at this
  refine ⟨w, wei_121, ?_⟩
  rw [r1, definable_formula_exists_arrays, eva_104, sub_le_iff_le_add, div_le_iff₀ tendsto_inv_pow_at_top_zero, ← g, ← g, ← g, r2] at wed_100
  rw [map_sub, map_sub]
  unfold exi_111 at wed_100 ⊢
  push_cast at wed_100
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
