import P.DominatedFunctional_M79335

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

namespace local_polynomial_reduction

theorem nat_cast_le_one_of_nonarchimedean_2 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem valuation_mul_exp_order {F : Type} [Field F] [NumberField F] (h_loc_12620 : finite_place_order_formula_and_gap) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_loc_12620 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem prime_matrix_derivation_condition {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_loc_12620 : finite_place_order_formula_and_gap) (h_inj_100 : residue_prime_bound) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (finite_place_contribution d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_loc_3991, -, h_loc_10654⟩ := h_inj_100 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with h_loc_22791
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_loc_10654
  set E : ℝ := Real.exp (e P * Real.log N) with h_loc_18443
  have h_loc_16184 : P (algebraMap k F π) * E = 1 := by
    rw [h_loc_18443, ← he]; exact valuation_mul_exp_order h_loc_12620 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_loc_16184, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hdi_100 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have height_bound_prod : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (nat_cast_le_one_of_nonarchimedean_2 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hdi_100 h_loc_3991
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have exists_square_parameter_configuration : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_loc_12620 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at exists_square_parameter_configuration
      have h_le_3117 : Real.exp (finite_place_contribution d x₀ e P) = E * N⁻¹ := by
        simp only [finite_place_contribution, h, hc, and_self, ite_true]
        rw [← h_loc_22791, h_loc_18443, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_le_3117, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right exists_square_parameter_configuration (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_le_3117 : finite_place_contribution d x₀ e P = e P * Real.log N := by
        simp only [finite_place_contribution, h, hc, ite_true, ite_false]; ring
      rw [h_le_3117, ← h_loc_18443, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (nat_cast_le_one_of_nonarchimedean_2 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_ne_zero_1198 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_le_3117 : Real.exp (finite_place_contribution d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [finite_place_contribution, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_ne_zero_1198,
        Real.exp_log hpos, ← h_loc_22791, h_loc_18443]
      ring
    rw [hmax] at hA
    rw [h_le_3117, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end local_polynomial_reduction

open local_polynomial_reduction in
theorem polynomial_local_reduction : local_polynomial_reduction := by
  intro h_loc_24806 h_loc_12620 h_inj_100 h_arg_11599 h_loc_8291 hTS h_loc_3728 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (h_loc_24806 k F (algebraMap k F)).1
  choose π hπ using (h_loc_24806 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : finite_place_exponent_condition k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_loc_3728 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, finite_place_contribution d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_loc_8291 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' h_loc_20689 h_exists_154 hc hsym
    have hw' : w' = w P := (h_loc_24806 k F (algebraMap k F)).2.1 P w' (w P) h_loc_20689 (hw P)
    subst hw'
    have uniformizer_ne_zero_1 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_arg_11599 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) h_exists_154 hc hsym
    exact prime_matrix_derivation_condition h_loc_12620 h_inj_100 d x₀ (finsum_over_fiber_eq_base_add_ite x₀ u) e P (π (w P)) ((map_ne_zero _).2 uniformizer_ne_zero_1) rfl hA hB

end w_arith.RelativeForm_1
