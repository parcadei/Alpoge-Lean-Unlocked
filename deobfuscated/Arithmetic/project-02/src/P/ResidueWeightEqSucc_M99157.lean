import P.RationalAdjointSpan_M74189

noncomputable section
namespace w_arith.EffectiveForm_1.ValuativeAbsoluteValue_2
open IntermediateFieldIndependence_2 SearchHeights_1 V.SchemeSetting_1
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def conjugate_absolute_value (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem conjugate_absolute_value_apply (b : Valuation Ω ℝ≥0) (a : Ω) : conjugate_absolute_value b a = (b a : ℝ) := rfl

theorem valuation_abs_nonarchimedean (b : Valuation Ω ℝ≥0) : IsNonarchimedean (conjugate_absolute_value b) := fun x y => by
  rw [conjugate_absolute_value_apply, conjugate_absolute_value_apply, conjugate_absolute_value_apply]
  exact_mod_cast b.map_add x y

theorem valuation_coe_pos_of_ne_zero (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def iterate_upper_bound : IterateUpperBound L t := ⟨⊥, inferInstance⟩

theorem absolute_value_constant_le_one (b : AbsoluteValueExtensionPoint L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (signed_level_action_growth_bounds : ValuationActionHypotheses L t)
include signed_level_action_growth_bounds

theorem projection_action_add_1 {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) :
    mul_volume_ball_le_lintegral_of_circle_average (fun b => φ b + ψ b) = mul_volume_ball_le_lintegral_of_circle_average φ + mul_volume_ball_le_lintegral_of_circle_average ψ := signed_level_action_growth_bounds.valuation_extension_condition_77.add φ ψ hφ hψ

theorem residue_weight_eq_succ (c : ℝ) {φ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) : mul_volume_ball_le_lintegral_of_circle_average (fun b => c * φ b) = c * mul_volume_ball_le_lintegral_of_circle_average φ :=
  signed_level_action_growth_bounds.valuation_extension_condition_77.smul c φ hφ

theorem projection_coloring_mono {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) (h : ∀ b, φ b ≤ ψ b) :
    mul_volume_ball_le_lintegral_of_circle_average φ ≤ mul_volume_ball_le_lintegral_of_circle_average ψ := by
  have hn : Isn_100 fun b => (-1 : ℝ) * φ b := signed_level_action_growth_bounds.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : Isn_100 fun b => ψ b + (-1 : ℝ) * φ b :=
    signed_level_action_growth_bounds.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average fun b => ψ b + (-1 : ℝ) * φ b :=
    signed_level_action_growth_bounds.valuation_extension_condition_77.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [projection_action_add_1 signed_level_action_growth_bounds hψ hn, residue_weight_eq_succ signed_level_action_growth_bounds (-1) hφ] at h1
  linarith

theorem positive_of_positive_projection {φ : AbsoluteValueExtensionPoint L t → ℝ} (hs : Isn_100 φ) (h0 : ∀ b, 0 ≤ φ b) (exi_122 : AbsoluteValueExtensionPoint L t) (analytic_polynomial_condition_of_special_linear : 0 < φ exi_122) :
    0 < mul_volume_ball_le_lintegral_of_circle_average φ := by
  obtain ⟨⟨N, hN⟩, dependent_of_height_axioms⟩ := hs
  obtain ⟨hu, -, -⟩ := signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N exi_122
  have hind : Isn_100 fun b => if AbsoluteValueExtensionPoint.SamePowerClasses N exi_122 b then exi_122.exists_adjoin_coeffs_of_valuation_cover N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : AbsoluteValueExtensionPoint.SamePowerClasses N exi_122 b ↔ AbsoluteValueExtensionPoint.SamePowerClasses N exi_122 b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := signed_level_action_growth_bounds.off N exi_122
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have h_loc_5752 := signed_level_action_growth_bounds.valuation_extension_condition_77.place N exi_122
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ exi_122 / exi_122.exists_adjoin_coeffs_of_valuation_cover N := div_pos analytic_polynomial_condition_of_special_linear hu
  have hle : ∀ b, φ exi_122 / exi_122.exists_adjoin_coeffs_of_valuation_cover N * (if AbsoluteValueExtensionPoint.SamePowerClasses N exi_122 b then exi_122.exists_adjoin_coeffs_of_valuation_cover N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN exi_122 b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have eval2_smul_of_is_homogeneous : Isn_100 fun b => φ exi_122 / exi_122.exists_adjoin_coeffs_of_valuation_cover N * (if AbsoluteValueExtensionPoint.SamePowerClasses N exi_122 b then exi_122.exists_adjoin_coeffs_of_valuation_cover N else 0) :=
    signed_level_action_growth_bounds.map₂ (fun u _ => φ exi_122 / exi_122.exists_adjoin_coeffs_of_valuation_cover N * u) _ _ (by simp) hind hind
  have hm := projection_coloring_mono signed_level_action_growth_bounds eval2_smul_of_is_homogeneous ⟨⟨N, hN⟩, dependent_of_height_axioms⟩ hle
  rw [residue_weight_eq_succ signed_level_action_growth_bounds _ hind, h_loc_5752] at hm
  have : 0 < φ exi_122 / exi_122.exists_adjoin_coeffs_of_valuation_cover N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem nonsingular_log_sup_coordinates {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := signed_level_action_growth_bounds.level iterate_upper_bound (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have szp_100 : ∀ s : Finset (Fin r),
        uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := signed_level_action_growth_bounds.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := szp_100 Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, mul_vec_mem_kernel⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) mul_vec_mem_kernel] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem exists_extension_one_lt_apply (intermediate_field_matrix_condition_8 : Bou_101) (hB : TrivialPolynomialReduction L t) : ∃ b : AbsoluteValueExtensionPoint L t, 1 < (b.1 t : ℝ) := by
  have commuting_matrix_polynomial_relation : Nonempty (AbsoluteValueExtensionPoint L t) := by
    obtain ⟨h_loc_11649, π, hπ, -⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents (iterate_upper_bound (L := L) (t := t))
    haveI := h_loc_11649
    haveI : Infinite (Place_1 L (iterate_upper_bound (L := L) (t := t)).1) := intermediate_field_matrix_condition_8.algebraic_field_condition_1 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place_1 L (iterate_upper_bound (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := commuting_matrix_polynomial_relation
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold eta_100 at h
    linarith
  · have eva_108 : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨h_gt_6, h_loc_21451⟩ := signed_level_action_growth_bounds.product _ eva_108
    have hex : ∃ b' : AbsoluteValueExtensionPoint L t, eta_100 (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := positive_of_positive_projection signed_level_action_growth_bounds h_gt_6 hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold eta_100 at hb'
      linarith
    have h3 := absolute_value_constant_le_one b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end ValuativeAbsoluteValue_2

open IntermediateFieldIndependence_2 ValuativeAbsoluteValue_2 in
theorem abs_valuation_compatibility : intermediate_field_place_condition_1 := by
  intro intermediate_field_matrix_condition_8 scale_dominates_family h_arg_10672 L Ω _ _ _ τ hB r n N x γ h_loc_9472 hneg
  have signed_level_action_growth_bounds := scale_dominates_family.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := h_loc_9472.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := h_loc_9472.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have h_le_4907 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := nonsingular_log_sup_coordinates signed_level_action_growth_bounds (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := nonsingular_log_sup_coordinates signed_level_action_growth_bounds (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨finite_place_sum_of_projective_image, hmf⟩ := signed_level_action_growth_bounds.product f eq_zero_of_rat_mul_integral
  obtain ⟨h_loc_12128, -⟩ := signed_level_action_growth_bounds.product τ h_le_4907
  have hBf : Isn_100 fun b : AbsoluteValueExtensionPoint L τ => (-1 : ℝ) * eta_100 (b.1 f) :=
    signed_level_action_growth_bounds.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) finite_place_sum_of_projective_image finite_place_sum_of_projective_image
  have hP : Isn_100 fun b : AbsoluteValueExtensionPoint L τ => max 0 ((-1 : ℝ) * eta_100 (b.1 τ)) :=
    signed_level_action_growth_bounds.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) h_loc_12128 h_loc_12128
  have h_loc_6414 : mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => (-1 : ℝ) * eta_100 (b.1 f)) = 0 := by
    rw [residue_weight_eq_succ signed_level_action_growth_bounds (-1) finite_place_sum_of_projective_image, hmf, mul_zero]
  have h_loc_19757 : 0 < mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L τ => max 0 ((-1 : ℝ) * eta_100 (b.1 τ)) := by
    obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := exists_extension_one_lt_apply signed_level_action_growth_bounds intermediate_field_matrix_condition_8 hB
    refine positive_of_positive_projection signed_level_action_growth_bounds hP (fun b => le_max_left _ _) exi_122 ?_
    have : 0 < Real.log (exi_122.1 τ : ℝ) := Real.log_pos analytic_polynomial_condition_of_special_linear
    refine lt_max_of_lt_right ?_
    unfold eta_100
    linarith
  have hfac : ∀ b : AbsoluteValueExtensionPoint L τ, conjugate_absolute_value b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [conjugate_absolute_value_apply, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ b : AbsoluteValueExtensionPoint L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * eta_100 (b.1 f) + max 0 ((-1 : ℝ) * eta_100 (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have h_loc_18580 : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (valuation_coe_pos_of_ne_zero b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have h_lt_1189 : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (valuation_coe_pos_of_ne_zero b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have core_of_structural_hypotheses : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at h_loc_18580; simp at h_loc_18580
    have h_lt_898 := valuation_coe_pos_of_ne_zero b.1 eq_zero_of_rat_mul_integral
    have h_loc_12998 := valuation_coe_pos_of_ne_zero b.1 h_le_4907
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h core_of_structural_hypotheses
      have hz : ∀ u, conjugate_absolute_value b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else mat_100 r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [conjugate_absolute_value_apply]
        split_ifs with hu
        · exact absolute_value_constant_le_one b (γ (u / 2))
        · unfold mat_100
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one h_loc_18580]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (h_arg_10672.le (conjugate_absolute_value b.1) hc hz).2 (valuation_abs_nonarchimedean b.1)
      rw [hfac, one_mul, conjugate_absolute_value_apply, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos h_loc_18580 n)] at this
    have com_109 := key 0 (by norm_num)
    have shifted_commutator_sandwich_eq_zero := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at com_109 shifted_commutator_sandwich_eq_zero
    have analytic_at_of_local_condition := Real.log_le_log (by positivity) com_109
    have l1 := Real.log_le_log (by positivity) shifted_commutator_sandwich_eq_zero
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at analytic_at_of_local_condition
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold eta_100
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : Isn_100 fun b : AbsoluteValueExtensionPoint L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    signed_level_action_growth_bounds.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := signed_level_action_growth_bounds.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := signed_level_action_growth_bounds.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : Isn_100 fun b : AbsoluteValueExtensionPoint L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    signed_level_action_growth_bounds.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := projection_coloring_mono signed_level_action_growth_bounds h3 h4 exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [projection_action_add_1 signed_level_action_growth_bounds h2 hP, projection_action_add_1 signed_level_action_growth_bounds h1 hBf, residue_weight_eq_succ signed_level_action_growth_bounds _ hA, residue_weight_eq_succ signed_level_action_growth_bounds _ hC, h_loc_6414] at hm
  show mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end w_arith.EffectiveForm_1
