import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical

namespace local_extension_condition_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem integral_projective_section_bound (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) {X : Frame Ω F}
    {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.complex_differentiable_iff_antilinear_zero X m i q ≤ 1) (β : S.monodromy_comparison_condition) : q * M.gen X β ^ m ∈ M.Pol_101 β := by
  obtain ⟨-, h_loc_11950, hgen, -, -⟩ := k.form.filtered_piece_le_homogeneous_image L Ω F t hB hg X b S M hM
  have com_102 : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, com_102 _ (hgen β).1, com_102 _ (hgen β).2.1⟩
  have h_loc_6467 : x.finrank_le_sum_local_contributions (-(m * X.K x)) q := by
    have := (k.has_100.algebraic_extension_condition_1 Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.finrank_le_sum_local_contributions (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.valuation_exponent_pow k.has_100.intermediate_field_polynomial_condition_holds_6 h0, h_loc_11950 β x hx])
  simpa using x.place_bound_const_mul k.has_100.intermediate_field_polynomial_condition_holds_6 h_loc_6467 hgx

theorem weighted_place_list_bound (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) (hca : has_valuation_lift) [IsCurveFunctionField Ω F] (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    {X : Frame Ω F} {l : Finset F} {transfer_of_algebraic_independent_images : ℕ} (hcan : frame_valuation_condition_1 L t X l transfer_of_algebraic_independent_images) (hl : l.Nonempty) (b : AbsoluteValueExtensionPoint L t)
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hP : IntegralModelGeneration X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (wed_100 : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    valuation_at_level (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (transfer_of_algebraic_independent_images * n) * frame_valuation X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, uniform_point_valuation_bound, -⟩ := k.form.filtered_piece_le_homogeneous_image L Ω F t hB hg X b S M hM
  have h_le_1258 := uniform_point_valuation_bound ((3 * n : ℕ) : ℤ) (by omega) v wed_100
  set t0 : Ω := if 1 < b.1 t then t else 1 with exc_101
  have h_loc_13295 : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [exc_101, h, h.le]
    · simp [exc_101, h, not_lt.1 h]
  have h_ne_zero_502 : t0 ≠ 0 := by
    intro h0
    have := h_loc_13295
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have h_loc_7015 : ∀ V : ValuationSubring F, PolynomialTraceRealization b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have eva_108 : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 eva_108)).1 hinv
      simp [exc_101, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [exc_101, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → frame_valuation X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (transfer_of_algebraic_independent_images * n) →
      valuation_at_level (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := transcendence_basis_specialization_step.centre L Ω F t hB X b S M hM.pre V hV
    have h_loc_11813 := hca L Ω F t hB hg X l transfer_of_algebraic_independent_images hcan b S M ∅ hP β V hβ
    obtain ⟨q, h_loc_8304, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [h_loc_7015 V hV, hqs] at h_loc_11813
    have h_ne_zero_939 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [h_ne_zero_502]
    have tan_101 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at h_loc_11813
      exact pow_ne_zero _ h_ne_zero_939 h_loc_11813.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at h_loc_11813
      exact pow_ne_zero _ h_ne_zero_939 h_loc_11813.symm
    set c1 : Ω := c * t0 ^ (transfer_of_algebraic_independent_images * n) with hc1
    have h_le_4032 : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ h_ne_zero_502)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.Pol_101 β := by
      refine integral_projective_section_bound k hB hg hM (by omega) ((X.R _ 0).smul_mem _ wed_100) (fun i => ?_) β
      simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, smul_div_assoc]
      rw [hM.toCompatibleValuationReductions.valuation_smul, map_inv₀]
      have h1 : M.complex_differentiable_iff_antilinear_zero X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, h_loc_13295]
        exact (h_le_1258 ▸ Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [h_le_4032]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, h_loc_8304⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (transfer_of_algebraic_independent_images * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [h_ne_zero_502]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, h_loc_11813, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ h_ne_zero_939))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : frame_valuation X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.exists_prime_lt_one_of_log_sum
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.exists_pow_value_lt hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have eva_108 : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      exact h0 (by rw [h_le_1258, eva_108, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup eva_108 fun i => M.complex_differentiable_iff_antilinear_zero X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have h_le_7427 : frame_valuation X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [h_le_1258, hi, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, hc0]
    have h_le_5496 : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [h_le_7427, map_zero])
    have hT : max 1 (b.1 t) ^ (transfer_of_algebraic_independent_images * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (transfer_of_algebraic_independent_images * n)) (div_ne_zero h_le_5496 (pow_ne_zero _ h_ne_zero_502)) (by
      rw [map_div₀, map_pow, h_loc_13295, div_mul_cancel₀ _ hT, h_le_7427])
    rw [map_div₀, map_pow, h_loc_13295] at this
    rw [h_le_7427, inv_pow, mul_comm]
    exact this


theorem linear_combination_le {mem_level_three_of_related la Q c a g transfer_of_algebraic_independent_images : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * mem_level_three_of_related + (3 * n * a + 1 - g) * (transfer_of_algebraic_independent_images * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * mem_level_three_of_related + 6 * transfer_of_algebraic_independent_images * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * mem_level_three_of_related + 6 * transfer_of_algebraic_independent_images * a - Q with hδ
  have prime_bound_le : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |mem_level_three_of_related| + 2 * |(1 - g) * transfer_of_algebraic_independent_images| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ prime_bound_le] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * mem_level_three_of_related - 2 * ((1 - g) * transfer_of_algebraic_independent_images) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * mem_level_three_of_related - 2 * ((1 - g) * transfer_of_algebraic_independent_images) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have spe_100 : x * mem_level_three_of_related ≤ x * |mem_level_three_of_related| := mul_le_mul_of_nonneg_left (le_abs_self mem_level_three_of_related) (by linarith)
    have finite_prime_condition_of_max_valuation_diff : -(((1 - g) * transfer_of_algebraic_independent_images) * x) ≤ |(1 - g) * transfer_of_algebraic_independent_images| * x := by
      have := neg_abs_le ((1 - g) * transfer_of_algebraic_independent_images)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem log_inverse_max_pow (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) (hB : TrivialPolynomialReduction L t) (exi_136 : ValuationActionHypotheses L t) (j : ℕ) :
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := transcendence_basis_specialization_step.discriminant_error_condition L Ω t hB
  have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t)) := by
    funext b
    simp only [matrix_bounds_of_pow, val_102, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [exi_136.valuation_extension_condition_77.smul _ _ hS, hM]; ring⟩
  exact exi_136.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem weighted_subspace_height_bot (exi_136 : ValuationActionHypotheses L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) :
    weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, compact_chart_density_gluing Ω w e = 1 := by
    rintro r e rfl w
    simp [compact_chart_density_gluing]
  have h0 : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), multiplier_one]
    rfl
  rw [weighted_subspace_height, h0, exi_136.valuation_extension_condition_77.exists_bounded_local_ideal_expansion]

end local_extension_condition_2

open local_extension_condition_2 in
theorem valued_tower_condition_holds : differential_valuation_condition_12 := by
  intro k transcendence_basis_specialization_step hca h_loc_21325 h_arg_11046 h_loc_15485 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, h_loc_3445⟩, -⟩ := h_arg_11046 L Ω F t hB hg ρ r E η ξ hE
  have h_loc_12260 : exists_linear_derivation_matrix Ω s = (3 : ℤ) • E.X.K := h_loc_3445
  have h_loc_20787 := hI.has_100 F E.X.x rfl E.l s hs0
  obtain ⟨hff, h_le_4646⟩ := (h_loc_15485 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have h_loc_4770 := k.has_100.algebraic_extension_condition_2 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set first_variable_not_mem_ideal := exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s) with h_loc_24386
  have hsym := hI.symm (exi_113 K t) first_variable_not_mem_ideal
  have extension_size_le : D * B (extension_set_of_finset t K E) (extension_set_of_finset t K E) = (D * B first_variable_not_mem_ideal first_variable_not_mem_ideal - 2 * E.k * (D * B (exi_113 K t) first_variable_not_mem_ideal)) / 9 := by
    simp only [extension_set_of_finset, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at h_le_4646 ⊢
    rw [← h_loc_24386] at h_le_4646 ⊢
    rw [hsym] at *
    push_cast at h_le_4646 ⊢
    rw [hff] at h_le_4646 ⊢
    ring
  have hfX : D * B (exi_113 K t) first_variable_not_mem_ideal = 3 * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) := by
    simp only [extension_set_of_finset, map_smul, map_sub, Rat.smul_def] at h_le_4646
    rw [← h_loc_24386, hff] at h_le_4646
    push_cast at h_le_4646
    linarith
  have hK : (E.X.K.finrank_adjoin_le_card_of_galois_labels : ℝ) = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := by exact_mod_cast h_loc_4770
  have exists_weighted_homogeneous_monic_relation : 0 < (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by
    rw [h_loc_12260, CartierDivisor.integral_relation_over_fraction_field, h_loc_4770]
    have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := h_loc_20787.volume exists_weighted_homogeneous_monic_relation
  rw [extension_size_le, hfX]
  suffices h : 9 * C.mem_level_three_of_related + 6 * E.k * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) ≤ D * B first_variable_not_mem_ideal first_variable_not_mem_ideal by linarith
  refine linear_combination_le (la := C.la) (c := c) (g := prime_matrix_condition_of_siegel_geometry Ω F) fun n hn => ?_
  obtain ⟨h_mem_1779, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have par_101 : (2 : ℤ) ≤ m := by omega
  have h_loc_8596 := (k.intermediate_valuation_condition_26 L Ω F t hB hg C).2.2 m par_101
  have h_loc_10861 := (k.reindex_witness_function L Ω F t hB hg C m par_101).1
  simp only [hCX] at h_loc_8596 h_loc_10861
  have hW : galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s) = E.X.R m 0 := by
    rw [h_loc_12260, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.has_100.field_algebra_condition_16 Ω F (m • E.X.K) (by
    rw [CartierDivisor.integral_relation_over_fraction_field, h_loc_4770]
    have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    nlinarith)
  rw [CartierDivisor.integral_relation_over_fraction_field, h_loc_4770, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) + 1 - prime_matrix_condition_of_siegel_geometry Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  obtain ⟨h_loc_20622, h_loc_21451⟩ := log_inverse_max_pow transcendence_basis_specialization_step hB exi_136 (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.valuation_group_data.degree L Ω t hB F F F).map_le (C.ν m) (fun b => valuation_at_level s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) h_loc_10861 (by rw [Submodule.map_id, ← hW]; exact h_mem_1779)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) h_loc_20622 (fun b v wed_100 => by
      obtain ⟨S, M, hP⟩ := (h_loc_21325 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := weighted_place_list_bound k transcendence_basis_specialization_step hca hB hg hE.can hl b hP hn wed_100
      show valuation_at_level s n b.1 v ≤ _ * frame_valuation C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, weighted_subspace_height_bot exi_136, h_loc_21451, h_loc_8596, hd] at hml
  rw [hW] at hvol
  have parabolic_automorphism_and_mul_inv : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [parabolic_automorphism_and_mul_inv] at hml
  push_cast at hml hvol ⊢
  linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
