import P.MemCompositeValuationIff_M41888
import P.InfinitePlaceApplyNatCast_M59626

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition.AlgebraicPoint

open w_arith.dyadic_derivation_condition.FinitePlaces_1

section ValuedFieldExtensions_1

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem field_point_coordinate_relation {M : ℕ} (s : FieldValuedPoint K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, wed_100⟩ := specialization_scaled_coordinates s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [val_aeval_div s hm (pow_mem (hx b).1 n) hinv, valuation_bound_of_curve_expansion s (hx b).1, wed_100, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem mem_valuation_domain_of_comparison {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have bounded_field_representation_one : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have height_bound_prod : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [bounded_field_representation_one] at height_bound_prod
  exact lt_irrefl _ height_bound_prod

variable [NumberField E]

theorem specialization_finite_set (height_data_reindex : bombieri_lang_conjecture_10) {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) (s : FieldValuedPoint K F) {π : FieldValuedPoint F E}
    (hπ : LocallyScaledValuation π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (h_mem_2192 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.finite_parameter_condition T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.PointTransferHypotheses (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := height_data_reindex F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => mem_valuation_domain_of_comparison hπ w.1 O hO ha
  have h_loc_21958 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_loc_8144 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_lt_299 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have h_ne_zero_1150 : s.val (Y.x b) ≠ 0 := specialization_bound_of_alg_size s hxb.1 (h_mem_2192 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 h_ne_zero_1150
  have h_loc_12721 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_le_4465⟩ := hx i
    have com_102 : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [val_aeval_div s (hy i).1 hxb.1 (h_mem_2192 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [com_102]
    exact h_loc_21958 _ (mem_composite_valuation_iff.1 hm).2 (by rwa [comp_val_apply] at h_le_4465)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    field_point_coordinate_relation s hk Y.x y hy hy0 (h_mem_2192 b) (Δ.homogeneous j l')
  obtain ⟨uniform_points_of_dehomogenization, h_arg_10250⟩ := mem_composite_valuation_iff.1 he
  rw [comp_val_apply] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ h_arg_10250).2.2 hlt
  have h_loc_18716 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, rea_104⟩ := mem_composite_valuation_iff.1 hrm
    have h_mem_2136 := h_loc_21958 _ rea_104 (by rwa [comp_val_apply] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, residue_congr_mul s hr1 uniform_points_of_dehomogenization, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_2136)).trans_lt hvu
  rcases hc O (fun c h_loc_6340 => h_loc_21958 c (hT c h_loc_6340) (hw c h_loc_6340)) j b hyb h_loc_12721 with ⟨l', hl'⟩ | ⟨x', h_loc_19464, h_arg_3009⟩
  · exact absurd hl' (not_le.2 (h_loc_18716 l'))
  have h_loc_1938 := h_arg_3009 l
  rw [(hE l).2] at h_loc_1938
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with h_arg_9824
  have h_loc_9611 := Δ.trace_constant_pos
  have h_lt_1113 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_loc_19464 h_loc_9611.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_loc_10126
  · rw [hw0, pow_zero] at h_loc_1938
    exact absurd h_loc_1938 (not_le.2 h_lt_1113)
  have h_mem_1438 : x' ∈ O := (O.valuation_le_one_iff x').1 h_loc_19464.le
  have h_loc_16290 := hsub x' h_mem_1438
  have hwx' := finite_place_le_inv_norm_of_lt_one w (h_lt_299 x' h_loc_19464)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have height_cons_one_le_sum : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_loc_9611.ne'] at h_loc_1938
        exact (pow_eq_zero_iff h_loc_10126.ne').1 (le_antisymm h_loc_1938 zero_le)
      rw [(Valuation.zero_iff _).1 height_cons_one_le_sum, point_val_zero, map_zero, zero_pow h_loc_10126.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_loc_18024 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_mem_2459 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_loc_1938 zero_le
    have hq := hsub _ h_mem_2459
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [valuation_bound_of_curve_expansion π h_arg_10250, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_loc_18024]
          rw [residue_congr_mul π hq (pow_mem h_loc_16290 _), valuation_bound_of_curve_expansion π h_loc_16290, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_loc_8144 _ h_mem_2459) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (one_lt_abs_norm_height_one w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end ValuedFieldExtensions_1

end w_arith.dyadic_derivation_condition.AlgebraicPoint
