import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FiniteSpans

open w_arith.IntermediateFieldIndependence_2

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsCurveFunctionField K L]

theorem ne_zero_of_order_one (P : Place_1 K L) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  intro h
  rw [h, Place_1.valuation_eq_exp_neg_order] at hz
  exact absurd hz (by norm_num)

theorem place_val_zero (hL : Bou_101) (P : Place_1 K L) : P.val (0 : L) = 0 := by
  simpa using P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (0 : K)

theorem place_matrix_identity (hL : Bou_101) (P : Place_1 K L) (z : L) (n : ℕ) : P.exists_extension_of_bounded_punctured z 0 n = 0 := by
  induction n with
  | zero => simp [Place_1.exists_extension_of_bounded_punctured]
  | succ n ih => simp [Place_1.exists_extension_of_bounded_punctured, ih, place_val_zero hL P]

theorem local_coeff_zero (hL : Bou_101) (P : Place_1 K L) (z : L) (i : ℤ) : P.exists_nonzero_coeff_expansion z i 0 = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion
  split_ifs
  · rfl
  · rw [place_matrix_identity hL P, place_val_zero hL P]

theorem local_condition_of_remainder (hL : Bou_101) (P : Place_1 K L) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : L) (n : ℕ) :
    P.finrank_le_sum_local_contributions 0 (P.exists_extension_of_bounded_punctured z f n) := by
  have h_loc_8439 := ne_zero_of_order_one P hz
  induction n with
  | zero =>
    change P.finrank_le_sum_local_contributions 0 (f * z ^ (-(P.valuation_pow_degree_le_of_total_degree_le f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.intermediate_field_polynomial_condition_holds_6 K L P _ _ hf (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
      omega
  | succ n ih =>
    change P.finrank_le_sum_local_contributions 0 ((P.exists_extension_of_bounded_punctured z f n - algebraMap K L (P.val (P.exists_extension_of_bounded_punctured z f n))) / z)
    by_cases h0 : P.exists_extension_of_bounded_punctured z f n - algebraMap K L (P.val (P.exists_extension_of_bounded_punctured z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.sub_residue_mem_next hL.field_extension_condition_31 ih).resolve_left h0
      right
      rw [P.ord_div hL.intermediate_field_polynomial_condition_holds_6 h0 h_loc_8439, hz]
      omega

theorem local_series_expansion (P : Place_1 K L) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le f + n),
      algebraMap K L (P.exists_nonzero_coeff_expansion z l f) * z ^ l) + z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) * P.exists_extension_of_bounded_punctured z f n := by
  have h_loc_8439 := ne_zero_of_order_one P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, Place_1.exists_extension_of_bounded_punctured]
    rw [mul_left_comm, ← zpow_add₀ h_loc_8439, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.valuation_pow_degree_le_of_total_degree_le f + n) (Finset.Ico (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f + n) f = P.val (P.exists_extension_of_bounded_punctured z f n) := by
      unfold Place_1.exists_nonzero_coeff_expansion
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.exists_extension_of_bounded_punctured z f (n + 1) * z = P.exists_extension_of_bounded_punctured z f n - algebraMap K L (P.val (P.exists_extension_of_bounded_punctured z f n)) :=
      div_mul_cancel₀ _ h_loc_8439
    have key : z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) * P.exists_extension_of_bounded_punctured z f n = algebraMap K L (P.val (P.exists_extension_of_bounded_punctured z f n)) *
        z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) + z ^ (P.valuation_pow_degree_le_of_total_degree_le f + ((n + 1 : ℕ) : ℤ)) * P.exists_extension_of_bounded_punctured z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ h_loc_8439]
      linear_combination (-(z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem the_104 (hL : Bou_101) (P : Place_1 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : CompatibleReductionLift b a) {z w : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hw : P.valuation_pow_degree_le_of_total_degree_le w = 1) (ha : P.finrank_le_sum_local_contributions 0 (a z)) :
    P.finrank_le_sum_local_contributions 0 (a w) := by
  have h1 := (hL.field_finset_condition K L P z a b hz hab).1.mpr ((hL.field_algebra_condition_4 K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.field_algebra_condition_4 K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.field_algebra_condition_4 K L P _).mp (h1 w hw')

theorem local_bound_of_frame_membership (hL : Bou_101) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : Place_1 K L)
    {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : P.finrank_le_sum_local_contributions (2 * P.valuation_pow_degree_le_of_total_degree_le (X.D z)) q := by
  have hq' : q ∈ galois_double_theta_translate K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.algebraic_extension_condition_1 K L _ q).mp hq' P
  have hK := hL.field_extension_condition_11 K L X P z hz
  convert h using 1
  simp [hK]

theorem residue_quotient_eq_zero (hL : Bou_101) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : Place_1 K L) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (ha : P.finrank_le_sum_local_contributions 0 (a z)) :
    X.exists_residue_specialization P (q * a z / X.D z) = 0 := by
  have hD := X.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 P hz
  have hK := hL.field_extension_condition_11 K L X P z hz
  apply hL.polynomial_algebra_condition_6 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.finrank_le_sum_local_contributions (-P.valuation_pow_degree_le_of_total_degree_le (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 hD).symm)
  have h1 := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (local_bound_of_frame_membership hL X hq P hz) ha) hi
  exact P.place_order_antitone (by omega) h1

theorem residue_of_uniformizer_combination (hL : Bou_101) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : CompatibleReductionLift b a) {q : L} (hq : q ∈ X.R 2 0) (P : Place_1 K L) {z w : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (hw : P.valuation_pow_degree_le_of_total_degree_le w = 1) : X.exists_residue_specialization P (q * a z / X.D z) = X.exists_residue_specialization P (q * a w / X.D w) := by
  have hDz := X.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 P hz
  have h_le_1648 := X.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have h_loc_24801 : CompatibleReductionLift b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have h_loc_6396 : P.finrank_le_sum_local_contributions 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ h_le_1648, sub_self])
  have h0 := residue_quotient_eq_zero hL X δ hq P hz (the_104 hL P b δ h_loc_24801 hw hz h_loc_6396)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.field_algebra_condition_23 K L X P _ _ 0).1, h0, add_zero]

theorem pole_order_interpolation_bound (hL : Bou_101) (P : Place_1 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : CompatibleReductionLift b a) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {e : ℤ} (h_loc_8439 : a z ≠ 0) (he : P.valuation_pow_degree_le_of_total_degree_le (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.valuation_pow_degree_le_of_total_degree_le f ≠ 0) :
    a f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a f) = P.valuation_pow_degree_le_of_total_degree_le f - 1 - e := by
  have hch : CharZero K := IsCurveFunctionField.field_identity_eq (F := L)
  have hD := (hL.field_finset_condition K L P z a b hz hab).2 f
  have hfc : ∀ i < P.valuation_pow_degree_le_of_total_degree_le f, P.exists_nonzero_coeff_expansion z i f = 0 := fun i hi => by
    simp [Place_1.exists_nonzero_coeff_expansion, hi]
  have hei_109 : ∀ i < P.valuation_pow_degree_le_of_total_degree_le f - 1 - e, P.exists_nonzero_coeff_expansion z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.valuation_pow_degree_le_of_total_degree_le f - 1 - e + 1 - P.valuation_pow_degree_le_of_total_degree_le f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.valuation_pow_degree_le_of_total_degree_le f - 1 - e - -e + 1 = P.valuation_pow_degree_le_of_total_degree_le f by ring]
    have h1 := (hL.field_algebra_condition_21 K L P z (a z) hz h_loc_8439).2
    have h2 := (hL.field_algebra_condition_21 K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, local_coeff_zero hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.field_algebra_condition_21 K L P z (a f) hz haf
  rcases lt_trichotomy (P.valuation_pow_degree_le_of_total_degree_le (a f)) (P.valuation_pow_degree_le_of_total_degree_le f - 1 - e) with h | h | h
  · exact absurd (hei_109 _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem local_fraction_representation (hL : Bou_101) (P : Place_1 K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : CompatibleReductionLift b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.finrank_le_sum_local_contributions 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : P.finrank_le_sum_local_contributions 0 (a z) := by
  by_contra H
  have h_loc_8439 : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.valuation_pow_degree_le_of_total_degree_le (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.valuation_pow_degree_le_of_total_degree_le (a z) with h_arg_13085
  have he : P.valuation_pow_degree_le_of_total_degree_le (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have h_loc_11950 : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le f := fun f hf h0 => (hR f hf).resolve_left h0
  have height_ratio_le : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le f = N → (e + 1) ∣ P.valuation_pow_degree_le_of_total_degree_le f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases lie_103 : N = 0
      · rw [hN, lie_103]
        exact dvd_zero _
      have ⟨haf, h_le_4113⟩ := pole_order_interpolation_bound hL P b a hab hz h_loc_8439 he he1 h0 (by omega)
      have hpos := h_loc_11950 _ (hA f hf) haf
      have h1 := ih (P.valuation_pow_degree_le_of_total_degree_le (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.valuation_pow_degree_le_of_total_degree_le f = P.valuation_pow_degree_le_of_total_degree_le (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, h_arg_7168⟩ := hfr z
  have hz' := ne_zero_of_order_one P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [h_arg_7168, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [h_arg_7168, h, zero_div])
  have h1 := height_ratio_le _ u hu hu0 (Int.toNat_of_nonneg (h_loc_11950 u hu hu0)).symm
  have h2 := height_ratio_le _ s hs hs0 (Int.toNat_of_nonneg (h_loc_11950 s hs hs0)).symm
  have h3 : P.valuation_pow_degree_le_of_total_degree_le z = P.valuation_pow_degree_le_of_total_degree_le u - P.valuation_pow_degree_le_of_total_degree_le s := by rw [h_arg_7168, P.ord_div hL.intermediate_field_polynomial_condition_holds_6 hu0 hs0]
  have h4 : (e + 1) ∣ P.valuation_pow_degree_le_of_total_degree_le z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FiniteSpans
