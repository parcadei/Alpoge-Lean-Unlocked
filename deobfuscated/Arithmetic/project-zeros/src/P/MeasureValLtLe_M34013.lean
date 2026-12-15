module

public import P.NegMulErrorBound_M48366
public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.DistZeroEqLocalTestNorm_M42848

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem zmod_sub_cast_sub_val {q auxiliary_matrix_minor q' : ℕ} [NeZero q] [NeZero auxiliary_matrix_minor] [NeZero q'] (h_arg_2971 : q' ≤ auxiliary_matrix_minor) (a : ZMod q)
    (x : ZMod q') (d : ZMod auxiliary_matrix_minor) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod auxiliary_matrix_minor)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have h_lt_943 : x.val < auxiliary_matrix_minor := lt_of_lt_of_le (ZMod.val_lt x) h_arg_2971
  have wed_100 : (((x.val : ℕ) : ZMod auxiliary_matrix_minor)).val = x.val := ZMod.val_natCast_of_lt h_lt_943
  have hle : (((x.val : ℕ) : ZMod auxiliary_matrix_minor)).val ≤ d.val := by rw [wed_100]; exact hxd
  rw [ZMod.val_sub hle, wed_100, Nat.cast_sub hxd]
  ring

private theorem measure_val_lt_le {auxiliary_matrix_minor : ℕ} [NeZero auxiliary_matrix_minor] (b : ℕ) {E : characteristic_locus → ZMod auxiliary_matrix_minor} (hE : siegel_uniformization_1 E) :
    thi_100 (fun o => (E o).val < b) ≤ (b : ℝ) / auxiliary_matrix_minor := by
  rw [uniform_event_pullback_eq hE (fun d : ZMod auxiliary_matrix_minor => d.val < b)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod auxiliary_matrix_minor => d.val) (Finset.univ.filter fun d : ZMod auxiliary_matrix_minor => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective auxiliary_matrix_minor h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod auxiliary_matrix_minor => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod auxiliary_matrix_minor => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem le_sqrt_add_residue_error {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + rational_ultrascale_residue_scale sc / 2 * √n := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ rational_ultrascale_residue_scale sc := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _
  have curve_point_vanishing_of_fiber_hypotheses : rational_ultrascale_residue_scale sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold rational_ultrascale_residue_scale neg_mul_error_bound
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_mem_1597 : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have h_lt_227 : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_loc_6340 : 1 / sc.T ≤ (rational_ultrascale_residue_scale sc / 2) ^ 2 := by
    rw [div_pow, curve_point_vanishing_of_fiber_hypotheses, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (h_mem_1597.trans hb) h_lt_227
    linarith
  set c := rational_ultrascale_residue_scale sc / 2 with hc
  have h_le_6229 : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have h_loc_13603 := Real.sqrt_nonneg n
  have h_loc_15558 := Real.sqrt_nonneg G
  have hlo_167 : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with hne_106 | hne_106
    · rw [Real.sq_sqrt hne_106]
    · rw [Real.sqrt_eq_zero_of_nonpos hne_106.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left h_loc_6340 hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg h_loc_15558 (mul_nonneg h_le_6229 h_loc_13603)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have hlo_102 : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' hlo_102 (by positivity) |>.2

private theorem residue_coordinate_error_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {auxiliary_matrix_minor : σ → ℕ} [∀ α, NeZero (auxiliary_matrix_minor α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ResidueCellEstimate w sc (auxiliary_matrix_minor α) (p' α)} (hζ : ∀ α, ResidueMomentBounds (ζ α))
    {E : characteristic_locus → ∀ α, ZMod (auxiliary_matrix_minor α)} (hE : siegel_uniformization_1 E) :
    isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y E) ^ 2 ≤
      ∑ α, profile_comparison sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (joint_iff_marginals_and_independence (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ parameter_fiber_set w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toInv_100.fix _ (hDs.1 α), (ζ α).toInv_100.mean _ (hDs.1 α)⟩
  have hZ2 : isi_100 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y E) ^ 2 = ∑ α, isi_100 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing hDs.2 mZ mZ
  have h_loc_10422 : ∀ α, isi_100 ((ζ α).Y fun o => E o α) ^ 2 ≤ profile_comparison sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).norm_sq_eq_step_sum _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => h_loc_10422 α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem indexed_divisibility_estimate (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates)
    (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (h_loc_14986 : ∀ α, profile_comparison sc.n (p' α) (p' α) ≤ ScaleDominates ^ 2)
    (h_arg_2971 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_ne_zero_248 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : Inv_100 w (∀ α, ZMod (q α)))
    (h_loc_21870 : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_arg_11802 : ∀ α, ResidueCellEstimate w sc (D α) (p' α)} (h_arg_6570 : ∀ α, ResidueMomentBounds (h_arg_11802 α))
    (hle : Le combine_residue_families_1 v (Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100) (δ' * √(Fintype.card σ))) (orbit_height : dist_le_of_observable_family_close v S Λ e₀)
    {X : characteristic_locus → ∀ α, ZMod (q' α)} (hX : siegel_uniformization_1 X) :
    isi_100 ((exists_algebraically_closed_lift 1 q' v).Y X) ≤ √(∑ α, profile_comparison sc.n (p' α) (p' α)) +
      ((δ' + rational_ultrascale_residue_scale sc / 2) * √(Fintype.card σ) + e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_le_5944 : ∀ α, q' α ≤ D α := fun α => by
    have h1 := h_arg_2971 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) integral_base_eq
    exact_mod_cast h3.trans h1
  obtain ⟨Isr_100, h_loc_14607, hDX⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, h_arg_5532⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) (Loc.exi_114 hX.1 h_loc_14607.1)
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A₁) :=
    uniform_pair_iff.2 ⟨hX, hA₁, (Indep.mono h_arg_5532 (random_variable_relation_refl A₁) (observable_relation_prime_power_zero_one X Isr_100)).symm⟩
  have h_loc_8749 : siegel_uniformization_1 (exi_114 A₁ (exi_114 X Isr_100)) := uniform_pair_iff.2 ⟨hA₁, uniform_pair_iff.2 ⟨hX, h_loc_14607, hDX.symm⟩, h_arg_5532⟩
  set eventual_valuation_property : characteristic_locus → ∀ α, ZMod (q α) := fun o => combine_residue_families_1 (A₁ o) (X o) with h_arg_12481
  have h_loc_5237 := Indep.finite_polynomial_system_estimate hA₁ h_arg_5532
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : siegel_uniformization_1 eventual_valuation_property := h_loc_5237.1
  have h_loc_24805 : Indep eventual_valuation_property Isr_100 := Indep.mono h_loc_5237.2 (random_variable_relation_refl _) (coordinate_pair_relation X Isr_100)
  have h_loc_25117 : siegel_uniformization_1 (fun o => (eventual_valuation_property o, Isr_100 o)) := uniform_pair_iff.2 ⟨hAa, h_loc_14607, h_loc_24805⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A₁ with hF'
  set u : w.A.M.F := (exists_algebraically_closed_lift 1 q' v).Y X with h_arg_6372
  have wed_100 : u = filtration_level_condition_bounded_filtration_map X (v.Y eventual_valuation_property ⊞₂ F') := by
    show (push (product_siegel_family_1 1 q' v)).Y X = _
    rw [push_family_apply_1 _ X A₁ h_loc_12507]
    rfl
  have h_loc_12846 : mem_polar_cone_1 u := mem_polar_cone_of_action_eq_zero ((exists_algebraically_closed_lift 1 q' v).mean X hX)
  have huF : bou_100 X u := (exists_algebraically_closed_lift 1 q' v).fix X hX
  have hcone := box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X
  have hsq : matrix_family_bilinear_form (v.Y eventual_valuation_property ⊞₂ F') u = isi_100 u ^ 2 := by
    rw [wed_100]
    exact (projection_pairing_bounds (BoxCone.clo_100 hcone.1 hcone.2) hcone.1.smul _).1
  set h_loc_16695 : w.A.M.F := (Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100).Y Isr_100 with h_arg_1509
  have h_loc_9272 : mem_polar_cone_1 h_loc_16695 := mem_polar_cone_of_action_eq_zero ((Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100).mean Isr_100 h_loc_14607)
  have h_loc_2754 : bou_100 Isr_100 h_loc_16695 := (Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100).fix Isr_100 h_loc_14607
  have h_loc_19530 : matrix_family_bilinear_form u h_loc_16695 = 0 := bilinear_form_eq_zero_of_indep hDX.symm h_loc_12846 huF h_loc_2754
  have h_loc_14307 : isi_100 u ^ 2 ≤ matrix_family_bilinear_form u ((v.Y eventual_valuation_property ⊞₂ F') ⊞₂ h_loc_16695) := by
    have h := pairing_box_add_of_opposite u (v.Y eventual_valuation_property ⊞₂ F') h_loc_16695
    rw [h_loc_19530, matrix_family_pairing_comm, hsq] at h
    linarith
  have h_loc_8202 : Indep Isr_100 (exi_114 A₁ X) :=
    ((Indep.indep_pair_reassoc h_arg_5532 hDX.symm).1).symm
  have h_loc_2296 : bou_100 (exi_114 A₁ X) (v.Y eventual_valuation_property) :=
    (v.fix eventual_valuation_property hAa).mono (observable_relation_comp_1 (exi_114 A₁ X) fun p => combine_residue_families_1 p.1 p.2)
  have h_loc_22249 : bou_100 (exi_114 A₁ X) F' :=
    ModularMeasures.bounded_and_zero_smul ((bounded_parameter_set_of_loc hA₁.1).mono (observable_relation_prime_power_zero_one A₁ X)) 1
  have h_le_8851 : (v.Y eventual_valuation_property ⊞₂ F') ⊞₂ h_loc_16695 = (v.Y eventual_valuation_property ⊞₂ h_loc_16695) ⊞₂ F' := by
    have h := (indep_dist_and_assoc h_loc_8202 h_loc_9272 h_loc_2754 h_loc_2296 h_loc_22249).2
    rw [binary_sum_comm, h, binary_sum_comm h_loc_16695]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with h_loc_16211
  have hle' : Le act' v (Inv_100.wei_100 fun α => (h_arg_11802 α).toInv_100) (δ' * √(Fintype.card σ)) :=
    inverse_action_le hle (fun a d => by funext α; simp [act', combine_residue_families_1]) (fun a d => by funext α; simp [act', combine_residue_families_1])
  set X₁ : characteristic_locus → ∀ α, ZMod (q α) := fun o => act' (eventual_valuation_property o) (Isr_100 o) with h_arg_2240
  have exists_normalized_moment_derivative : dist (v.Y eventual_valuation_property ⊞₂ h_loc_16695) (v.Y X₁ ⊞₂ h_loc_16695) ≤ δ' * √(Fintype.card σ) := hle'.2 eventual_valuation_property Isr_100 h_loc_25117
  have h_loc_13590 : siegel_uniformization_1 X₁ := by
    have h := (Indep.finite_polynomial_system_estimate hA₁ h_arg_5532 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((Isr_100 o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', eventual_valuation_property, combine_residue_families_1, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set h_loc_19598 : characteristic_locus → ∀ α, ZMod (D α) := fun o α => Isr_100 o α - (((X o α).val : ℕ) : ZMod (D α)) with h_arg_12624
  have h_loc_7340 : siegel_uniformization_1 (exi_114 h_loc_19598 X) :=
    siegel_uniformization_1.finite_polynomial_system_estimate (uniform_pair_iff.2 ⟨h_loc_14607, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have h_loc_18125 : Indep X h_loc_19598 := (uniform_pair_iff.1 h_loc_7340).2.2.symm
  have h_loc_20444 : Indep A₁ (exi_114 X h_loc_19598) :=
    Indep.mono h_arg_5532 (random_variable_relation_refl A₁) (observable_relation_comp_1 (exi_114 X Isr_100) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have h_loc_17535 : Indep X (exi_114 A₁ h_loc_19598) := (Indep.indep_pair_reassoc h_loc_20444 h_loc_18125).2
  set X₂ : characteristic_locus → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (h_loc_19598 o) with h_arg_5352
  have h_loc_21759 : siegel_uniformization_1 X₂ :=
    (Indep.finite_polynomial_system_estimate hA₁ h_loc_20444 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have h_loc_5176 : ∀ α, siegel_uniformization_1 fun o => Isr_100 o α := ((joint_iff_marginals_and_independence (E := fun α o => Isr_100 o α)).1 h_loc_14607).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (Isr_100 o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (Isr_100 o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', eventual_valuation_property, h_loc_19598, combine_residue_families_1]
    rw [zmod_sub_cast_sub_val (h_le_5944 α) (A₁ o α) (X o α) (Isr_100 o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_arg_2971 α
  have hpr : thi_100 (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc thi_100 (fun o => X₁ o ≠ X₂ o) ≤ IntegralFieldRealization.real (⋃ α, {o | (Isr_100 o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, IntegralFieldRealization.real {o | (Isr_100 o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (measure_val_lt_le (q' α) (h_loc_5176 α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have h_loc_19431 := orbit_height X₁ X₂ h_loc_13590 h_loc_21759 _ (by positivity) hτ1 hpr
  have h_loc_24512 : bou_100 (exi_114 A₁ h_loc_19598) (v.Y X₂) :=
    (v.fix X₂ h_loc_21759).mono (observable_relation_comp_1 (exi_114 A₁ h_loc_19598) fun p => act' p.1 p.2)
  have h_loc_24233 : bou_100 (exi_114 A₁ h_loc_19598) F' :=
    ModularMeasures.bounded_and_zero_smul ((bounded_parameter_set_of_loc hA₁.1).mono (observable_relation_prime_power_zero_one A₁ h_loc_19598)) 1
  have h_loc_11630 : matrix_family_bilinear_form u (v.Y X₂ ⊞₂ F') = 0 := bilinear_form_eq_zero_of_indep h_loc_17535 h_loc_12846 huF (ModularMeasures.exists_uniform_witt_bound_1 h_loc_24512 h_loc_24233)
  have h_le_1245 : dist ((v.Y eventual_valuation_property ⊞₂ h_loc_16695) ⊞₂ F') ((v.Y X₁ ⊞₂ h_loc_16695) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact exists_normalized_moment_derivative
  have h_loc_15222 : dist ((v.Y X₁ ⊞₂ h_loc_16695) ⊞₂ F') ((v.Y X₂ ⊞₂ h_loc_16695) ⊞₂ F') ≤
      e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_loc_19431
  have h_loc_9808 : dist ((v.Y X₂ ⊞₂ h_loc_16695) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ isi_100 h_loc_16695 := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, dist_add_right_1]
  have hdist : dist ((v.Y eventual_valuation_property ⊞₂ h_loc_16695) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + isi_100 h_loc_16695 :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add h_le_1245 h_loc_15222)) h_loc_9808)
  have hlip := pairing_sub_le_dist_mul_norm u ((v.Y eventual_valuation_property ⊞₂ h_loc_16695) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [h_loc_11630, sub_zero] at hlip
  rw [h_le_8851] at h_loc_14307
  have h_loc_9076 : isi_100 h_loc_16695 ≤ √(∑ α, profile_comparison sc.n (p' α) (p' α)) + rational_ultrascale_residue_scale sc / 2 * √(Fintype.card σ) := by
    exact le_sqrt_add_residue_error hT (Nat.cast_nonneg _) (residue_coordinate_error_estimate h_arg_6570 h_loc_14607)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + isi_100 h_loc_16695 with hR
  have hlo_118 : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := matrix_norm_nonneg u
  have h_loc_3471 : isi_100 u ≤ R := by
    have h2 : isi_100 u ^ 2 ≤ isi_100 u * R :=
      h_loc_14307.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, profile_comparison sc.n (p' α) (p' α)) +
      ((δ' + rational_ultrascale_residue_scale sc / 2) * √(Fintype.card σ) + e₀ + Λ * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [h_loc_9076]
  exact h_loc_3471.trans hfin

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NumberFieldIntegration_1
