import P.ExistsJointModularModel_M34108
import P.AbsNormSpanPairPos_M44107
import P.NumberFieldDegreeConditionHolds_M52525
import P.InfinitePlaceApplyLeHouse_M10255
import P.SumLogPlacesEqLogNorm_M12761
import P.IdealNormConditionHolds_M91635

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace polynomial_identity_condition

variable {F : Type} [Field F] [NumberField F]

theorem distinguished_ideal_ne_bot : distinguished_ideal_1 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem log_norm_le_twice_rank_mul_discriminant :
    Real.log (Ideal.absNorm (distinguished_ideal_1 F)) ≤ 2 * (finrank ℚ F * log_discriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_exists_127 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have hlt_101 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [h_exists_127]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd hlt_101 (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h_lt_205 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have exh_100 : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * log_discriminant F := by
    rw [log_discriminant, h_exists_127, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold distinguished_ideal_1
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hlt_101.ne') (by exact_mod_cast h_lt_205.ne'), exh_100]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * log_discriminant F := by
    rw [← exh_100]
    exact Real.log_le_log (by exact_mod_cast h_lt_205) (by exact_mod_cast hR)
  linarith

end polynomial_identity_condition


open polynomial_identity_condition w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.exists_small_integral_coordinates w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition.local_coordinates_polynomial_valuation_bound in
theorem polynomial_identity_of_valuation_and_bound : auxiliary_core_condition := by
  intro hB F _ _ x hx0 hx1
  have hP : w_arith.ridout_form_condition.number_field_polynomial_condition_27 := w_arith.ridout_form_condition.reduce_polynomial_estimate w_arith.F.ideal_norm_condition_holds_1
  obtain ⟨h_le_6087, h_le_8774, -⟩ := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F
  obtain ⟨p, q, tan_101, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero tan_101
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have h_loc_17049 : (q : F) ≠ 0 := by exact_mod_cast hq
  have h_loc_17082 : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have h_loc_19057 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self h_loc_17082]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < degree_exponential_bound F := by linarith
  have h_loc_19600 : 0 ≤ AbcStatement_1.ht ((p : F) / q) := by unfold AbcStatement_1.ht; positivity
  have pairing_sub_left : 0 ≤ number_field_bound_1 2 F := by unfold number_field_bound_1; positivity
  have h_lt_1269 : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 h_loc_17049)
  have h_loc_7251 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, h_loc_22791⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2 -
      Real.log (degree_exponential_bound F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, degree_exponential_bound F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) := by
    intro w
    rw [h_loc_22791]; dsimp only
    rw [Real.exp_sub (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2 - Real.log (degree_exponential_bound F)),
      Real.exp_sub (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2), Real.exp_log hμ, Real.exp_log (h_lt_1269 w)]
    have := (h_lt_1269 w).ne'
    field_simp
  have height_bound_prod : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (number_field_bound_1 2 F - 2 - Real.log (degree_exponential_bound F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [h_loc_22791]
    calc ∏ w : InfinitePlace F, Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2 -
          Real.log (degree_exponential_bound F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2 -
          Real.log (degree_exponential_bound F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2 -
          Real.log (degree_exponential_bound F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (number_field_bound_1 2 F - 2 - Real.log (degree_exponential_bound F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (abs_norm_span_pair_pos hq), div_eq_mul_inv]
  have h_loc_22759 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fractional_span_pair_ne_zero hq
  have h_loc_4412 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (distinguished_ideal_1 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero h_loc_22759) (FractionalIdeal.coeIdeal_ne_zero.2 distinguished_ideal_ne_bot)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (distinguished_ideal_1 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [height_bound_prod, map_mul, Rat.cast_mul, norm_inverse_span_eq_inv_abs_norm, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (distinguished_ideal_1 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact distinguished_ideal_ne_bot)
    have h_loc_5018 : Real.log (degree_exponential_bound F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
      unfold degree_exponential_bound
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_diff_61 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * log_discriminant F ≤ number_field_bound_1 2 F - 2 - Real.log (degree_exponential_bound F) := by
      rw [h_loc_5018]; unfold number_field_bound_1; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (distinguished_ideal_1 F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (number_field_bound_1 2 F - 2 - Real.log (degree_exponential_bound F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans log_norm_le_twice_rank_mul_discriminant ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N h_loc_4412 (fun w => by rw [h_loc_22791]; exact Real.exp_pos _) hnorm
  have h_loc_8545 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (distinguished_ideal_1 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (distinguished_ideal_1 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ h_loc_22759, one_mul]
  have h_mem_2308 : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (distinguished_ideal_1 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← h_loc_8545]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, h_ne_zero_72, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_mem_2308 p (Ideal.subset_span (by simp)))
  obtain ⟨c, extension_size_le, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_mem_2308 q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_le_1119 : ∀ w, 0 < N w := fun w => by rw [h_loc_22791]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [h_le_1119 w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (h_lt_1269 w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (h_lt_1269 w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have h_loc_16403 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have h_loc_13638 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) :=
    fun w => le_trans (by rw [← h_loc_16403]; exact le_max_left _ _) (hU w).2
  have h_loc_10956 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) :=
    fun w => le_trans (by rw [← h_loc_16403]; exact le_max_right _ _) (hU w).2
  have h_loc_25108 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [h_loc_25108, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [h_loc_25108]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have h_ne_zero_1249 : 0 ≤ AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F := by linarith
  have he : Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F) =
      Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have h_loc_1940 := Real.exp_pos (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2)
  have abv_100 : 6 * Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) ≤
      Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F) := by
    have h_loc_8971 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have h_loc_5725 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [h_loc_8971]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left h_loc_5725 h_loc_1940.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2)) →
      lie_hom_of_commutator z ≤ AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F := by
    intro z hz
    have := generator_bound_of_house_le (Real.one_le_exp h_ne_zero_1249) (house_le_of_forall_norm_le fun w => (hz w).trans abv_100)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨h_ne_zero_72, Ideal.sub_mem _ extension_size_le h_ne_zero_72⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have eva_108 : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 h_loc_17082) (mul_ne_zero hu0 h_loc_19057)) (mul_ne_zero hu0 h_loc_17049)
    apply eva_108
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [h_loc_13638 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, h_loc_13638 w, h_loc_10956 w]
  · rw [hac]; exact hlh c fun w => by linarith [h_loc_10956 w]
  · linarith
  · have hE : Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 3) * 2 ≤
        Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) := by
      have : Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 2) =
          Real.exp (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (AbcStatement_1.ht ((p : F) / q) + number_field_bound_1 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← h_loc_16403] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end w_arith.Flat.LieFactorIsomorphism
