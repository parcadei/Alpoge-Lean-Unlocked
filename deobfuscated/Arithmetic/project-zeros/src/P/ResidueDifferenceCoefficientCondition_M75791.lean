module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.LocalExponentSumSubCorrection_M52190
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
import P.DisjointAverageNormDistBounds_M28661
import P.FiniteCoordinateStabilizerFinite_M94947
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueClassMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem residue_difference_coefficient_condition (q q' : ℕ) [NeZero q] [NeZero q'] :
    padic_coefficient_condition (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem residue_error_power_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {dA d D' : ℝ} (h_le_1245 : dA ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (h_ne_zero_9 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 +
      4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ^ 2) :
    dA + d ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have hu0 : 0 < u := by linarith
  have ten_101 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = (u ^ 900)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h3 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = (u ^ 300)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 = (u ^ 100)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h_loc_18083 : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← ten_101]
    norm_num
  have h_loc_23 : sc.T = u ^ 8100 := by
    rw [← ten_101]
    norm_num
  have abv_100 : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have spe_100 : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_loc_10516 : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := h_loc_23
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := spe_100
        _ ≤ sc.T := adj_101
    exact lt_irrefl _ h_loc_10516
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have polynomial_differentiation : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ≤ 2 * u ^ 81 := by
    have analytic_norm_bound_eq : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ h_ne_zero_9 (by rwa [h_loc_18083] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 1 := by
      rw [h_loc_18083, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have h_le_97 : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ a ^ 2 := by
    rw [h_loc_18083, h2, polynomial_differentiation, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ≤ 8 * a ^ 2 := by
    have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [polynomial_differentiation]
      exact hinv 219 218 (by norm_num)
    have spe_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq spe_100
    nlinarith
  have matrix_submodule_bound_combined : 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have spe_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by rw [h3]; positivity
    nlinarith
  have h_loc_19758 : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ has_matrix_derivative_at_ratio (by positivity) two_ne_zero).mp this
  have h_loc_8957 : dA ≤ 2 * a := by
    have : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have h_le_3014 : 6 * a ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have analytic_polynomial_condition_of_special_linear : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact abv_100
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem neg_mul_error_absorb {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * N + prime_power_residue_family_condition.neg_mul_error_bound sc 3) :
    D ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have hu0 : 0 < u := by linarith
  have ten_101 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = (u ^ 54000)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h3 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = (u ^ 18000)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 = (u ^ 6000)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h5 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (u ^ 2000)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h_loc_23053 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← ten_101]
    norm_num
  have h_loc_23 : sc.T = u ^ 486000 := by
    rw [← ten_101]
    norm_num
  have h_le_5537 : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have spe_100 : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h_loc_10516 : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := h_loc_23
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := spe_100
        _ ≤ sc.T := adj_101
    exact lt_irrefl _ h_loc_10516
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have eq_zero_of_rat_mul_integral : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have h_le_2322 : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have harnack_imaginary_part : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have h_le_6834 : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have h_loc_14596 : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans h_le_5537 (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h_loc_14596
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have h_loc_201 : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    rw [h4, h2]; positivity
  have h_le_5091 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * N ≤ e / 2 * D + 30 * f := by
    have shifted_commutator_sandwich_eq_zero : (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * N ≤
        (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * (10 * u ^ 243) + (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * D := by
      rw [← h_loc_23053, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have mul_106 : (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← h_loc_201]
      nlinarith [mul_le_mul_of_nonneg_right harnack_imaginary_part h_le_5091]
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem bounded_filtration_map_smul_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} (X : characteristic_locus → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    filtration_level_condition_bounded_filtration_map X (K • z) = K • filtration_level_condition_bounded_filtration_map X z := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X
  have hp := closed_cone_projection_spec hc.1 hc.2 z
  refine FiniteWeights_9.projection_eq_of_optimality hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [bilinear_form_smul_left, bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [gauss_valuation_smul, bilinear_form_smul_invariant, show filtration_level_condition_bounded_filtration_map X z = Had_100.proj {y | bou_100 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem bilinear_error_smul {w : com_125.FlatUltrafilterModel} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : matrix_family_bilinear_form (A ⊞₂ B) v ≤ matrix_family_bilinear_form L v + e * isi_100 v) : matrix_family_bilinear_form (c • A ⊞₂ c • B) v ≤ matrix_family_bilinear_form (c • L) v + (c : ℝ) * e * isi_100 v := by
  rw [← MetricCone.smul_metric_cone_box, MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * matrix_family_bilinear_form (A ⊞₂ B) v ≤ (c : ℝ) * (matrix_family_bilinear_form L v + e * isi_100 v) := this
    _ = (c : ℝ) * matrix_family_bilinear_form L v + (c : ℝ) * e * isi_100 v := by ring

theorem bilinear_lower_bound_smul {w : com_125.FlatUltrafilterModel} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : isi_100 L ^ 2 - d ≤ matrix_family_bilinear_form Q L) : isi_100 (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ matrix_family_bilinear_form (c • Q) (c • L) := by
  rw [MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * isi_100 L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (isi_100 L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * matrix_family_bilinear_form Q L := this
    _ = (c : ℝ) * (c : ℝ) * matrix_family_bilinear_form Q L := by ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueClassMeasure
