import P.MatrixBoundsOfEntrywiseApprox_M90298

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem dvd_of_common_eval_zero {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem valuation_subring_le_of_center_le {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem exists_inverse_with_denominator_1 {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (wed_100 : Place_1 K v)
include wed_100
theorem valuation_entry_le_factor_mul_norm_sq {g h : F} (symmetric_shear_conjugation : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ sum_109 (v h) ≤ sum_109 (v g) := by
  rw [weight_le_of_valuation_le (by simpa) (by simpa), wed_100.1, wed_100.1]; simp
theorem valuation_le_one_iff_nonneg {g : F} : v g ≤ 1 ↔ 0 ≤ sum_109 (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [sum_compl_eq_zero_of_nonneg]
  · simpa [order_one_of_is_big_o] using valuation_entry_le_factor_mul_norm_sq wed_100 n one_ne_zero
theorem valuation_linear_fraction_eq_one {g : F} (symmetric_shear_conjugation : g ≠ 0) (h : sum_109 (v g) = 0) : v g = 1 :=
  eq_of_coordinates_eq (by simpa) one_ne_zero (by rw [wed_100.1, multiplier_one]) (by rw [h, order_one_of_is_big_o])
theorem algebra_map_mem_valuation_subring (c : K) : algebraMap K F c ∈ v.valuationSubring := (valuation_le_one_iff_nonneg wed_100).2 (wed_100.2 c).ge
theorem inv_nat_cast_mem_valuation_subring (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using algebra_map_mem_valuation_subring wed_100 (n : K)⁻¹
theorem smul_derivation_mem_valuation_subring (h : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (algebra_map_mem_valuation_subring wed_100 c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (valuation_le_one_iff_nonneg wed_100).2 ((h g z).1 ((valuation_le_one_iff_nonneg wed_100).1 hg))
variable [CharZero F] {t g : F} (ht : sum_109 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (symmetric_shear_conjugation : g ≠ 0)
  {m : ℕ} (hm : sum_109 (v g) = m)
include ht hE symmetric_shear_conjugation hm
omit [CharZero F] in
theorem coordinate_pow_mem_of_homogeneous_system : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → exists_integral_adjoint_separator E g ∈ v.valuationSubring) ∧ t * exists_integral_adjoint_separator E g ∈ v.valuationSubring ∧
    t * (m * E (exists_integral_adjoint_separator E g) + exists_integral_adjoint_separator E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, sum_compl_eq_zero_of_nonneg] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (valuation_entry_le_factor_mul_norm_sq wed_100 one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, order_one_of_is_big_o] at this; omega
  have h_mem_716 : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := eq_of_coordinates_eq (by simpa) (by simp [t0]) (by rw [← map_pow, wed_100.1, wed_100.1])
    (by rw [sum_compl_coordinates_pow (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have pair_eq_code_of_equality : f ≠ 0 := right_ne_zero_of_mul (hf ▸ symmetric_shear_conjugation)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : exists_integral_adjoint_separator E f ∈ v.valuationSubring := by rw [exists_integral_adjoint_separator, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (exists_inverse_with_denominator_1 f1)
  have e1 : t * exists_integral_adjoint_separator E g = m * E t + t * exists_integral_adjoint_separator E f := by
    rw [hf, exists_integral_adjoint_separator, exists_integral_adjoint_separator, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have add_le_mul_add_div := hE _ h_mem_716
  have mul_pow_add_sq_le := hE _ add_le_mul_add_div
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (exists_integral_adjoint_separator E g) + exists_integral_adjoint_separator E g ^ 2) = m * (m * E (E t) + t * E (exists_integral_adjoint_separator E f) + 2 * exists_integral_adjoint_separator E f * E t) + t * exists_integral_adjoint_separator E f ^ 2 by
      linear_combination m * e2 + (exists_integral_adjoint_separator E g + exists_integral_adjoint_separator E f) * e1]
    vr
omit [CharZero F] in
theorem valuation_log_deriv_power_le_one {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * exists_integral_adjoint_separator E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := coordinate_pow_mem_of_homogeneous_system wed_100 ht hE symmetric_shear_conjugation hm
  have h_mem_716 : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * exists_integral_adjoint_separator E g + β') ^ n = t ^ k * (β * (t * exists_integral_adjoint_separator E g) + t * β') ^ n by
      rw [show β * (t * exists_integral_adjoint_separator E g) + t * β' = t * (β * exists_integral_adjoint_separator E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (exists_integral_adjoint_separator E g) + exists_integral_adjoint_separator E g ^ 2 / 7) + β * exists_integral_adjoint_separator E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * exists_integral_adjoint_separator E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * exists_integral_adjoint_separator E g ^ 2 / 56) < v (α * exists_integral_adjoint_separator E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (exists_integral_adjoint_separator E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := coordinate_pow_mem_of_homogeneous_system wed_100 ht hE symmetric_shear_conjugation hm
  have h_mem_716 : t ∈ v.valuationSubring := t1.le
  have inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using inv_nat_cast_mem_valuation_subring wed_100 7
  rcases hn with rfl | hn
  · have evr_100 := a0 rfl
    have blm_100 := hE _ evr_100
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have cont_diff_at_smul_fderiv_apply := inv_nat_cast_mem_valuation_subring wed_100 m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have evr_100 : t * (X - α * exists_integral_adjoint_separator E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * exists_integral_adjoint_separator E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (exists_integral_adjoint_separator E g) + exists_integral_adjoint_separator E g ^ 2)) +
      β * (t * exists_integral_adjoint_separator E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun com_109 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 com_109) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at evr_100
    obtain ⟨c1, c2⟩ := sh (k := 3) evr_100 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have blm_100 : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem h_mem_716 evr_100) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem inv_seven_mem_valuation_subring cont_diff_at_smul_fderiv_apply))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) blm_100 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e evr_100
  rw [show α * exists_integral_adjoint_separator E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * exists_integral_adjoint_separator E g ^ 2 / 56 by push_cast; ring] at evr_100
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, sum_compl_eq_zero_of_nonneg] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * exists_integral_adjoint_separator E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 evr_100
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * exists_integral_adjoint_separator E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have h_loc_24075 : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using inv_nat_cast_mem_valuation_subring wed_100 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (valuation_subring_le_of_center_le (r := (t * exists_integral_adjoint_separator E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : exists_integral_adjoint_separator E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (valuation_subring_le_of_center_le (r := t * α * exists_integral_adjoint_separator E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end w_arith.distance_configuration_condition
