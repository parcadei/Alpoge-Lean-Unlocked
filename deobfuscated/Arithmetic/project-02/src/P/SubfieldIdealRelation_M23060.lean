import P.IsDedekindOrder_M64888
import P.Core_M11301
import P.AbsoluteValueBoundOfInterpolation_M41878
import P.DedekindBoundOfWittGrowth_M77581
import P.ExtendedNonnegativeEstimate_M83680

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial EffectiveForm_1
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem bounded_sum_min {α : Type} [Pol_100 α] {f g : α → ℝ} (hf : SublatticeShiftAndTailConditions fun a => exi_112 (f a)) (hg : SublatticeShiftAndTailConditions fun a => exi_112 (g a)) :
    SublatticeShiftAndTailConditions fun a => exi_112 (min (f a) (g a)) := (hf.exi_114 hg).bounded_sum_of_size_le_1 fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem bounded_sum_rpow_half {α : Type} [Pol_100 α] {f : α → ℝ} {g : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hg : SublatticeShiftAndTailConditions g) (h : ∀ a, 1 ≤ f a) :
    SublatticeShiftAndTailConditions fun a => f a ^ ((g a : ℝ) / 2) := (hf.bounded_sum_absolute_value_pow hg).bounded_absolute_sum_of_le fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem bounded_sum_ratio_min : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry =>
    exi_112 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := SublatticeShiftAndTailConditions.bounded_sum_inv_nat_cast fun p : ℕ × ℕ × ℕ × eval_translated_entry => p.1
  have h2 := SublatticeShiftAndTailConditions.bounded_sum_inv_nat_cast fun p : ℕ × ℕ × ℕ × eval_translated_entry => p.2.2.1
  have h3 : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => p.2.2.2.val⁻¹ := SublatticeShiftAndTailConditions.bounded_sum_inv (by fun_prop)
  have h4 : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => (p.1 : ℝ) := by fun_prop
  have h5 : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => (p.2.2.1 : ℝ) := by fun_prop
  refine bounded_sum_min (SublatticeShiftAndTailConditions.bounded_sum_map_of_inv_bound ?_ ?_) (SublatticeShiftAndTailConditions.bounded_sum_map_of_inv_bound ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) h2
  · exact ((SublatticeShiftAndTailConditions.const _).bounded_sum_absolute_value_mul h3).bounded_sum_absolute_value_mul h5
  · exact ((SublatticeShiftAndTailConditions.const _).bounded_sum_absolute_value_mul h1).bounded_sum_absolute_value_mul ((SublatticeShiftAndTailConditions.const _).bounded_sum_absolute_value_mul h2)
  · exact ((SublatticeShiftAndTailConditions.const _).bounded_sum_absolute_value_mul h4).bounded_sum_absolute_value_mul ((SublatticeShiftAndTailConditions.const _).bounded_sum_absolute_value_mul h5)

theorem dedekind_bound_of_real_estimate (hV : Val.EquivariantRadialContraction) (hIP : dedekind_extension_condition_72) (h_loc_12389 : dedekind_reduction_condition_3) : dedekind_integrality_condition_28 := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, h_loc_12389⟩ := h_loc_12389
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (exi_112 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) (bounded_sum_rpow_half (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop)
      ((t₂.comp bounded_sum_ratio_min).bounded_sum_absolute_value_max (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases h_le_5601 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB exists_weighted_homogeneous_monic_relation hN hw
    exfalso
    apply h_le_5601
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, lie_103⟩ := h_le_5601
  have h_loc_11357 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_loc_19003 : (0 : ℝ) < N₀ := by exact_mod_cast lie_103
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have has_matrix_derivative_at_ratio : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := h_loc_12389 d has_matrix_derivative_at_ratio
  set A₁' := max A₁ 0 with h_arg_9928
  set A₂' := max A₂ 0 with h_arg_2861
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with h_arg_4920
  have h_le_86 : 0 ≤ A₁' := le_max_right _ _
  have h_le_1096 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [h_arg_4920, h_arg_2861, h_arg_9928, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB exists_weighted_homogeneous_monic_relation hN hw σ r R φ hφ h_loc_11712 h_loc_15843 q hq
  have hfin : FiniteDimensional base_field⟮X.x⟯ K := (hV.relation_of_nonmembership base_field K X s b hB).2.1
  have det_eq_weight_two_minor := hB.two
  have hrR : r ≤ R := by
    have eva_108 : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (h_loc_15843.2 ⟨0, by omega⟩ ⟨1, by omega⟩ eva_108).1.trans (h_loc_15843.2 _ _ eva_108).2
  have hr : 0 < r := h_loc_15843.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set CartierOperator : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with h_le_745
  have h_le_1703 : 0 ≤ CartierOperator := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ T : ℂ, ∀ χ : {χ : SmoothCurve_1.ProjectiveCoordinateCover K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : base_field) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (CartierOperator * ∑ i, g i T) := by
    intro T χ
    have wed_100 : (fun a => ‖χ.1.1 (algebraMap base_field K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB exists_weighted_homogeneous_monic_relation hN hw χ.1.1 r R φ hφ (wed_100 ▸ h_loc_11712) (wed_100 ▸ h_loc_15843)
    have hρ : ‖χ.1.1 (X.x - algebraMap base_field K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨h_lt_505, noe_100⟩ := hi _ rfl
    rw [hρ] at h_lt_505 noe_100
    have eval2_smul_of_is_homogeneous : ‖χ.1.1 ((q : base_field) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [eval2_smul_of_is_homogeneous]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ CartierOperator * g i T := by
          have hbd' := noe_100.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact absolute_value_of_subextension.field_range_le_of_ratios_generate hw (norm_nonneg _) h_lt_505 hr hR h_le_86 (abs_nonneg _)
            has_matrix_derivative_at_ratio.le (min_le_right _ _) hbd'
      _ ≤ CartierOperator * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) h_le_1703
  have h_le_5521 : finrank_adjoin_le_card_of_galois_labels X ≤ N₀ := by omega
  have h_loc_18314 : ∀ T : ℂ, (∑' χ : {χ : SmoothCurve_1.ProjectiveCoordinateCover K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : base_field) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (CartierOperator * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : SmoothCurve_1.ProjectiveCoordinateCover K σ // χ.1 X.x = T},
          ENNReal.ofReal (CartierOperator * ∑ i, g i T) := ENNReal.tsum_le_tsum (exists_ad_nilpotent_eigenvector_of_row_pairings T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := absolute_value_of_subextension.elliptic_relation_descent σ X.x T
          have h2 : (finrank base_field⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast h_le_5521
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (CartierOperator * ∑ i, g i T) =
      ENNReal.ofReal CartierOperator * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul h_le_1703, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have mea_102 : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have h_loc_17422 : (N₀ : ℝ) * CartierOperator * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have h_loc_15205 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have tan_101 : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have ten_101 := Real.rpow_le_one tan_101 hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        CartierOperator * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have h_le_4336 : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le h_loc_15205
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * CartierOperator * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * CartierOperator * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = CartierOperator * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ CartierOperator * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [h_arg_4920]
          linarith
      _ ≤ 1 := hsplit ▸ ten_101
  unfold SmoothCurve_1.embedding_pair_size
  calc ∫⁻ T : ℂ, ∑' χ : {χ : SmoothCurve_1.ProjectiveCoordinateCover K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : base_field) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (CartierOperator * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono h_loc_18314
    _ = (N₀ : ENNReal) * ENNReal.ofReal CartierOperator * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => mea_102 i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal CartierOperator * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * CartierOperator * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * CartierOperator) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h_loc_17422
    _ = 1 := ENNReal.ofReal_one

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.ConePolynomialSystem

theorem subfield_ideal_relation : dedekind_fiber_condition := fun g =>
  PrimeDegreeBounds.dedekind_bound_of_real_estimate g.val (PrimeDegreeBounds.dedekind_bound_of_witt_growth g.val (PrimeDegreeBounds.absolute_value_bound_of_interpolation g.has_100 g.val local_norm_condition_of_archimedean_bound) (number_field_absolute_value_law_holds g.has_100 g.val) intermediate_ring_property)
    PrimeDegreeBounds.extended_nonnegative_estimate

end w_arith.EffectiveForm_1
