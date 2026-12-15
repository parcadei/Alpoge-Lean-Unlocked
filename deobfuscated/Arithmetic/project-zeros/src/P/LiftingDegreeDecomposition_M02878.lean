module

public import P.NegMulErrorBound_M48366
public import P.DivScaleLeError_M64267
public import P.OrderedPairApproximationScaleBound_M02454
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.FiltrationEstimateOfIndep_M18884
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueUltralimit

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

private theorem le_mono_error {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_le_5470 => (h.2 A X h_le_5470).trans hδ⟩

private theorem analytic_bounds_log_modulus (hT : modular_divisibility_data_condition_1 sc) {Q : ℕ} [NeZero Q] (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q a) : FiniteIndexData.dist_le_of_observable_family_close J.toEquivariantApproximation.toInv_100 (Real.log Q) 8 (neg_mul_error_bound sc 1) := by
  have pol_110 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
  have hpi := scale_estimate_of_card_and_log_bounds (σ := Unit) hT (by simpa using pol_110) (Q := fun _ => Q) (fun _ => h_loc_21966)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : characteristic_locus → ZMod Q, siegel_uniformization_1 Z → siegel_uniformization_1 (f ∘ Z) := fun Z int_109 => int_109.comp (uniform_fibers_of_equiv f)
  have h_loc_18042 : thi_100 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_loc_18042
  have hY : ∀ Z : characteristic_locus → ZMod Q,
      (Inv_100.wei_100 fun _ : Unit => J.toEquivariantApproximation.toInv_100).Y (f ∘ Z) = J.toEquivariantApproximation.toInv_100.Y Z := by
    intro Z
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun α : Unit => J.toEquivariantApproximation.toInv_100.Y fun o => (f ∘ Z) o α) = _
    rw [PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem translated_fiber_transform (Q q : ℕ) [NeZero Q] [NeZero q] :
    padic_coefficient_condition (fun p : ZMod Q × ZMod q => residue_shift_2 Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // residue_shift_2 Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [residue_shift_2]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [residue_shift_2]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem residue_shift_assoc_exception_card {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (hlo_172 : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        residue_shift_2 Q q' (residue_shift_2 Q q p.1 p.2.1) p.2.2 ≠ residue_shift_2 Q q p.1 (residue_shift_2 q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        residue_shift_2 Q q' (residue_shift_2 Q q p.1 p.2.1) p.2.2 ≠ residue_shift_2 Q q p.1 (residue_shift_2 q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have hdi_100 : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [hdi_100]; omega), hdi_100]
    simp only [residue_shift_2, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        residue_shift_2 Q q' (residue_shift_2 Q q p.1 p.2.1) p.2.2 ≠ residue_shift_2 Q q p.1 (residue_shift_2 q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem lifting_degree_decomposition (hT : modular_divisibility_data_condition_1 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    neg_mul_error_bound sc 1 + 2 * (1 / sc.T) + neg_mul_error_bound sc 1 + 8 * int_to_lex_product τ S ≤ neg_mul_error_bound sc 2 := by
  have h_loc_102 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_loc_102
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_102
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul h_loc_18580.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_mem_1138 : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg h_loc_18580.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one h_loc_18580.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have spe_100 : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg h_loc_18580.le, one_div]; norm_num
  have hk : int_to_lex_product τ S ≤ 1 / sc.T := by
    unfold int_to_lex_product
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [spe_100] at neg_three_quarters_lt_im h_mem_1138
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have polynomial_relation_iff : 0 < sc.T ^ 2 := by positivity
      have combined_bound_eq : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, combined_bound_eq, mul_one_div, div_le_div_iff₀ (by positivity) polynomial_relation_iff]
      nlinarith
    linarith
  have h32 := ModularDensity.div_scale_le_error hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_loc_18580 _
  have h_loc_23 : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have h_le_335 : neg_mul_error_bound sc 1 = (u ^ 3)⁻¹ := by
    unfold neg_mul_error_bound
    rw [pow_one, Real.rpow_neg h_loc_18580.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have h_lt_179 : neg_mul_error_bound sc 2 = u⁻¹ := by
    unfold neg_mul_error_bound
    rw [Real.rpow_neg h_loc_18580.le, hu]; norm_num
  have h_loc_2716 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_loc_23] at h_loc_102
    exact (not_le.2 hlt) h_loc_102
  have h3 : 3 * neg_mul_error_bound sc 1 ≤ neg_mul_error_bound sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [h_le_335, h_lt_179, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have h_loc_20242 : 0 ≤ neg_mul_error_bound sc 1 := by rw [h_le_335]; positivity
  have hlo_156 : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ neg_mul_error_bound sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 h_loc_18580]
    linarith
  nlinarith

theorem exists_pair_approximation_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.InvariantPairApproximation sc Q a)
    (_J' : w.InvariantPairApproximation sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a) {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q' b}, ResidueMomentBounds ζ → ResidueMomentBounds ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → modular_divisibility_data_condition_1 sc →
    Le (residue_shift_2 q q') ζ.toInv_100 ζ'.toInv_100 (neg_mul_error_bound sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' hlo_172 h_loc_1783 h_loc_20916 h_le_3885 h_loc_21966 hT
  have h_loc_102 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_102
  have h_loc_18580 : 0 < sc.T := by linarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_1227 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_loc_19907 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_16462 : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_1227.le h_loc_19907) hlo_172
  have h_le_5445 : q' ≤ q := by exact_mod_cast h_loc_16462
  have h_loc_20828 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_ne_zero_1243 h_ne_zero_1227.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right tan_101.le (one_le_pow₀ pol_110)
    linarith
  have h_loc_10152 := NonnegativeLogarithms.ten_mul_rpow_le_scale hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
  have h_le_3461 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (residue_shift_2 Q q') J.toEquivariantApproximation.toInv_100 ζ'.toInv_100 (neg_mul_error_bound sc 1) :=
    FlatUltrafilter.ordered_pair_approximation_scale_bound hab J J' h_loc_20916 h_le_3885 J₂ hζ' h_loc_20828 h_loc_21966 hT
  have h_loc_16211 : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => residue_shift_2 q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have h_loc_19040 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.square_corner_bounds_map 1 Prod.fst
      (FiniteIndexData.exi_108 (fun p : ZMod Q × ZMod q => residue_shift_2 Q q p.1 p.2) (translated_fiber_transform Q q) J.toEquivariantApproximation.toInv_100))
      (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition ζ.toInv_100)) (1 / sc.T) := by
    intro P hP
    have hP' : siegel_uniformization_1 fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q h_loc_1783 h_le_3461 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have h_loc_20222 : valuation_of_directional_difference (fun o => (P o).1) (exists_uniform_adjoint_residual_bound fun o => (P o).2) = fun o => residue_shift_2 Q q (P o).1 (P o).2 := by
      funext o; simp [residue_shift_2, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [h_loc_20222] at h
    show dist (J.toEquivariantApproximation.toInv_100.Y (fun o => residue_shift_2 Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (P o).1))
      (ζ.toInv_100.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have orbit_height := analytic_bounds_log_modulus hT h_loc_21966 J
  have h_loc_18314 := residue_shift_assoc_exception_card (Q := Q) h_le_5445
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one tan_101]; exact h_loc_16462
  have hd := FiniteIndexData.comparison_of_bijective_action h_loc_16211 (translated_fiber_transform Q q) 1 h_loc_19040 orbit_height (div_nonneg h_ne_zero_1227.le tan_101.le) hτ1
    (by convert h_loc_18314 using 3; ext p; simp) hle
  refine le_mono_error hd (lifting_degree_decomposition hT (div_nonneg h_ne_zero_1227.le tan_101.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg h_loc_18580.le]; norm_cast]
    rw [div_le_iff₀ tan_101, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueUltralimit
