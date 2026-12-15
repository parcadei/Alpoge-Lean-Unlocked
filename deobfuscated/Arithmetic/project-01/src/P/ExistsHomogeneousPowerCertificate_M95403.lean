module
public import P.ExistsLargerSubfieldContainingFinset_M00393

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2
open Dual Polynomial
open scoped NNReal

private theorem pow_sub_eq_of_mul_eq {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem exists_homogeneous_power_certificate (s : AbsoluteValueExtensionPoint) (L : Subfield base_field) (π : base_field) (h_loc_9611 : PrimePowerFiberScaling s s.v L π)
    (E : IntermediateField L base_field) [FiniteDimensional L E] {y : base_field} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold PrimePowerFiberScaling at h_loc_9611
  obtain ⟨-, uniformizer_ne_zero_1, -, com_102⟩ := h_loc_9611
  have h_ne_zero_271 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have exists_weighted_homogeneous_monic_relation : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → base_field := fun i => algebraMap L base_field (p.coeff i) * y ^ i with ha
  have scaled_root_bound : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L base_field (p.coeff i)) = s.v π ^ m := fun i hi =>
    com_102 _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra eva_108
    push_neg at eva_108
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (eva_108 i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [scaled_root_bound, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨m768693, hmi⟩ := hcoeff i hci
  obtain ⟨exists_uniform_theta_exponent, h_le_2117⟩ := hcoeff j hcj
  have heq' : s.v π ^ m768693 * s.v y ^ i = s.v π ^ exists_uniform_theta_exponent * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, h_le_2117] using heq
  have reduce_prime_power : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h_le_1623 : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, m768693 - exists_uniform_theta_exponent, pow_sub_eq_of_mul_eq h_ne_zero_271 hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, exists_uniform_theta_exponent - m768693, pow_sub_eq_of_mul_eq h_ne_zero_271 hvy heq'.symm h⟩

public theorem finite_set_valuation_criterion : exists_larger_subfield_containing_finset := by
  intro s L π C h_loc_9611
  classical
  let E := IntermediateField.adjoin L (C : Set base_field)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with h_loc_22791
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have h_exists_167 : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, matrix_comparison_of_local_data, entry_bound_and_exists_pullback, m, hm⟩ := exists_homogeneous_power_certificate s L π h_loc_9611 E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial matrix_comparison_of_local_data entry_bound_and_exists_pullback
    exact ⟨m * l, by rw [h_loc_22791, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold PrimePowerFiberScaling at h_loc_9611
  obtain ⟨h_mem_518, uniformizer_ne_zero_1, h_loc_6046, -⟩ := h_loc_9611
  have h_ne_zero_271 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, h_loc_22616⟩ ⟨z, hz, h_loc_8439, h_le_1494⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 h_loc_8439,
        by rw [map_mul, mul_pow, h_loc_22616, h_le_1494, zpow_add₀ h_ne_zero_271]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, h_loc_22616⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, h_loc_22616, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have h_loc_1383 : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, h_mem_518⟩, uniformizer_ne_zero_1, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ h_loc_1383))
  obtain ⟨y₀, hy₀, h_arg_7139, h_arg_13490⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, h_arg_2196, h_arg_1424, he0, h_loc_16974⟩ : ∃ (y₁ : base_field) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero h_arg_7139, by rw [map_inv₀, inv_pow, h_arg_13490, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, h_arg_7139, h_arg_13490, h, hdvd⟩
  have h_lt_194 : s.v y₁ < 1 := by
    by_contra has_independent_restrictions
    push_neg at has_independent_restrictions
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ has_independent_restrictions
    rw [h_arg_1424, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' h_loc_6046 (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set base_field) hc, ?_⟩
  unfold PrimePowerFiberScaling
  refine ⟨hy₁, h_arg_2196, h_lt_194, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := h_exists_167 y hy hy0
  obtain ⟨q, rfl⟩ := h_loc_16974 m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← h_arg_1424, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2
