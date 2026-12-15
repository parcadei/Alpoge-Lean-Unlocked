import P.OneLeLogarithmicFieldHeight_M39189
import P.IdealEstimateLinearIndependence_M28107
import P.IdealNormConditionHolds_M91635

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem two_le_degree_exponential_bound : 2 ≤ degree_exponential_bound F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_3 F)
  have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold degree_exponential_bound
  nlinarith

theorem six_le_exp_two : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem degree_bound_le_exp_height : 3 * degree_exponential_bound F ≤ Real.exp (2 * logarithmic_field_height F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_discriminant_nonneg_3 F
  have hx : Real.exp (log_discriminant F) ≤ Real.exp (2 * log_discriminant F) := Real.exp_le_exp.2 (by linarith)
  have has_deriv_at_linear_mul_difference : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * degree_exponential_bound F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := by
        unfold degree_exponential_bound; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * log_discriminant F) := by
        gcongr
        exact six_le_exp_two
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * log_discriminant F) := by
        rw [Real.exp_add, Real.exp_add, has_deriv_at_linear_mul_difference]
    _ ≤ Real.exp (2 * logarithmic_field_height F) := Real.exp_le_exp.2 (by unfold logarithmic_field_height; nlinarith)

theorem exists_balanced_integral_coordinates (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, degree_exponential_bound F * Real.exp (AbcStatement_1.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * degree_exponential_bound F * Real.exp (AbcStatement_1.ht t)) ∧
      AbcStatement_1.ht t - Real.log 2 ≤ log_residue_norm x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F := by
  classical
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < degree_exponential_bound F := lt_of_lt_of_le two_pos two_le_degree_exponential_bound
  obtain ⟨a', c', h_arg_13827, height_ratio_le⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_arg_13827
  have h_loc_16767 : (a' : F) / (c' : F) = t := height_ratio_le
  have h_loc_1039 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have global_bound_of_local_estimates : (a' : F) = t * c' := by rw [← h_loc_16767]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, blo_104⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ne_150 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_4412 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at blo_104; exact h_ne_150 blo_104
  have h_loc_14352 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at blo_104; exact h_ne_150 blo_104
  have h_exists_108 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [blo_104]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_loc_1039
    rw [hz', global_bound_of_local_estimates]; ring
  have h_loc_13546 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_loc_4412 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_loc_18845 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_loc_14352 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : w_arith.F.log_residue_norm c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [blo_104, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold w_arith.F.log_residue_norm
    rw [← Real.log_mul h_loc_18845.ne' h_loc_13546.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := AbcStatement_1.ht t with h_arg_10915
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have dimension_eq := w_arith.F.ideal_norm_condition_holds_1 F a' c' hc0
  rw [h_loc_16767, hnorm] at dimension_eq
  have h_loc_19600 : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set iterated_twisted_derivation : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with h_le_1960
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have height_bound_prod : ∏ w, iterated_twisted_derivation w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have h_loc_23489 : ∀ w, iterated_twisted_derivation w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have h_le_5137 : ∀ w, Real.exp h ≤ 2 * iterated_twisted_derivation w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : iterated_twisted_derivation w = Real.exp h / max 1 (w t) := by
      simp only [h_le_1960]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have h_mem_1851 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact h_loc_4412
  obtain ⟨u, hu, h_loc_19390⟩ := ideal_estimate_linear_independence F (J : FractionalIdeal (𝓞 F)⁰ F) iterated_twisted_derivation h_mem_1851 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, height_bound_prod, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log h_loc_13546]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := h_exists_108 x hxJ
  have hxw : ∀ w : InfinitePlace F, degree_exponential_bound F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * degree_exponential_bound F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := h_loc_19390 w
    have a1 := mul_le_mul_of_nonneg_left (h_le_5137 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (h_loc_23489 w) (by positivity : (0 : ℝ) ≤ 3 * degree_exponential_bound F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have dimension_eq_1 := w_arith.F.ideal_norm_condition_holds_1 F z x hx0
  rw [hzx] at dimension_eq_1
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have h_loc_21832 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_loc_6997 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h_lt_583 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have h_loc_1400 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have hei_109 : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ w_arith.F.log_residue_norm x := by nlinarith
    unfold log_residue_norm w_arith.derivation_finset_prod
    rw [le_div_iff₀ h_loc_9470]
    refine le_trans ?_ (Real.log_le_log h_lt_583 (le_max_right _ _))
    unfold w_arith.F.log_residue_norm at hei_109
    linarith
  ·
    have height_linear_forms_le : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * degree_exponential_bound F * iterated_twisted_derivation w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_loc_19390 w).2 _)
        _ = (3 * degree_exponential_bound F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * degree_exponential_bound F) (iterated_twisted_derivation w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, height_bound_prod]
    have h_loc_15716 : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = w_arith.F.log_residue_norm x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log h_loc_21832, h_loc_15716, ← Real.exp_log h_lt_583]
      unfold w_arith.F.log_residue_norm
      rw [← Real.exp_add]; ring_nf
    rw [e, h_loc_1400]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right height_linear_forms_le (Real.exp_pos _).le
      _ = (3 * degree_exponential_bound F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end w_arith.AllDegreesForm_1
