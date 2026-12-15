module
public import P.VanishingBoundLeOfApprox_M26707

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1.PolynomialDifferentials
open MvPolynomial
open scoped Polynomial

theorem bal_100 {f H G : BinaryPolynomial_1} {cs : ℚ} {C0 card_common_zeros_le_of_not_dvd a κ c1 e1 weighted_idempotent_presentation bounded_weighted_family_estimate pol_105 N B : ℝ}
    (analytic_geometry : 1 ≤ C0) (hκ : 0 < κ) (h_loc_9485 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (finite_group_eq : 0 ≤ card_common_zeros_le_of_not_dvd)
    (hcs : cs ≠ 0) (h_loc_8932 : 0 < bounded_weighted_family_estimate) (h_arg_13423 : weighted_idempotent_presentation ≤ a / 2) (h_arg_312 : weighted_idempotent_presentation ≤ 1 / (2 * (a + κ)))
    (h_arg_8732 : weighted_idempotent_presentation ≤ 1 / 2)
    (h_le_3895 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * hom_100 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (pol_110 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (polynomial_relation_iff : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (h_loc_16037 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ card_common_zeros_le_of_not_dvd * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, pol_105 ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ bounded_weighted_family_estimate * Y ^ (1 / 6 : ℝ)) →
      (∀ i, weighted_idempotent_presentation * Y ≤ (z i).1 ∧ weighted_idempotent_presentation * (z i).1 ≤ Y ∧ weighted_idempotent_presentation * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        weighted_idempotent_presentation * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ card_common_zeros_le_of_not_dvd * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max pol_105 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set intermediate_field_continuity := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set h_loc_9313 := max (max pol_105 1) (intermediate_field_continuity ^ 8) with h_arg_3532
  set weighted_integrality_condition := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with h_le_477
  set CyclotomicBaseField := card_common_zeros_le_of_not_dvd * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have lie_103 : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with h_loc_21456
  have h_le_6454 : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have h_mem_1528 : 0 < Y := by linarith
  have scale_eq : B = Y ^ (3 / 2 : ℝ) := by rw [h_loc_21456, ← Real.rpow_mul hB0]; norm_num
  have h_loc_22259 : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value intermediate_field_continuity h_loc_9313 weighted_integrality_condition CyclotomicBaseField Y
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    two_thirds_power_comparison hκ h_loc_9485 h_le_6454 (hT z hz).1.1 (by rw [← scale_eq]; exact (hT z hz).2.2.2.1)
      (by rw [← scale_eq]; exact (hT z hz).2.2.2.2)
  have first_period_eq : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply card_int_interval_le _ _ first_period_eq
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := exists_ad_nilpotent_eigenvector_of_row_pairings z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have h_loc_23187 : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have hlo_133 : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      card_common_zeros_le_of_not_dvd * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    sum_log_norm_le_1 hκ h_loc_9485 he1 hB lie_103 h_loc_16037 polynomial_relation_iff T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have h_le_3987 := card_le_image_card_mul_fiber_bound T _ hlo_133
  have h_le_2585 : 0 ≤ CyclotomicBaseField := by rw [hKf]; positivity
  have h_le_3667 : 0 ≤ weighted_integrality_condition := by rw [h_le_477]; positivity
  have h_lt_359 : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h_le_2883 : 1 ≤ h_loc_9313 := by rw [h_arg_3532]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) * (weighted_integrality_condition / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have h_loc_5409 : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_mem_1528.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) lie_103]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have h_loc_24648 : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ h_loc_22259 hB0
    rw [hsq] at h_le_3987
    calc (T.card : ℝ) ≤ _ := h_le_3987
      _ ≤ (2 * (a + κ) * Y) * (card_common_zeros_le_of_not_dvd * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * card_common_zeros_le_of_not_dvd * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * card_common_zeros_le_of_not_dvd *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * CyclotomicBaseField * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left h_le_2883 (by positivity : 0 ≤ 2 * (a + κ) * CyclotomicBaseField),
            mul_nonneg h_le_2585 hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_le_6454 (by norm_num)
      rw [← scale_eq] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h_loc_21528 : card_common_zeros_le_of_not_dvd * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ CyclotomicBaseField := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) finite_group_eq
    have h_le_4256 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * CyclotomicBaseField :=
      h_le_3987.trans (mul_le_mul_of_nonneg_left h_loc_21528 (Nat.cast_nonneg _))
    by_cases h_loc_15676 : h_loc_9313 ≤ Y
    · rcases T.eq_empty_or_nonempty with h_loc_17865 | ⟨z0, h_loc_8439⟩
      · rw [h_loc_17865, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * h_loc_9313 := mul_nonneg (by positivity) (by linarith only [h_le_2883])
        exact mul_nonneg (mul_nonneg h_le_2585 (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 h_loc_8439
      have hlb := period_value_height_bound hκ h_loc_9485 hc1 h_le_3895 pol_110 z0 hz.1.1 hz.1.2 hz.2.1
      rw [← h_le_477] at hlb
      have h_loc_15166 : Y ^ (19 / 20 : ℝ) ≤ weighted_integrality_condition / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [h_loc_21456, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 h_le_3667
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have h_loc_24366 : Y ^ (5 / 6 : ℝ) ≤ (weighted_integrality_condition / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h_le_6454 (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul h_mem_1528.le]; norm_num
          _ ≤ (weighted_integrality_condition / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_15166 (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) lie_103
      have h_le_4588 : pol_105 ≤ Y := by
        have : pol_105 ≤ h_loc_9313 := by rw [h_arg_3532]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have h_le_2715 : intermediate_field_continuity ^ 8 ≤ Y := by
        have : intermediate_field_continuity ^ 8 ≤ h_loc_9313 := by rw [h_arg_3532]; exact le_max_right _ _
        linarith
      have hWp : 0 < bounded_weighted_family_estimate * Y ^ (1 / 6 : ℝ) := by positivity
      have height_bound_scaled_monomial : ∀ z ∈ T, weighted_idempotent_presentation * Y ≤ z.1 ∧ weighted_idempotent_presentation * z.1 ≤ Y ∧ weighted_idempotent_presentation * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          weighted_idempotent_presentation * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings z hz
        have hv1 := (hT z hz).2.2.2.1
        have polynomial_span_condition_holds := (hT z hz).2.2.2.2
        rw [← scale_eq]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have height_cons_one_le_sum : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right h_arg_13423 h_mem_1528.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right h_arg_312 hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right h_arg_8732 hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right h_arg_8732 height_cons_one_le_sum, polynomial_span_condition_holds]
      have h_loc_20672 := integer_pair_count_of_triple_condition T
        (fun z => weighted_idempotent_presentation * Y ≤ z.1 ∧ weighted_idempotent_presentation * z.1 ≤ Y ∧
          weighted_idempotent_presentation * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ weighted_idempotent_presentation * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (bounded_weighted_family_estimate * Y ^ (1 / 6 : ℝ)) hWp first_period_eq
        (fun z hz => ⟨le_trans (by positivity) (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).1, (exists_ad_nilpotent_eigenvector_of_row_pairings z hz).2⟩)
        (fun z hz => ⟨height_bound_scaled_monomial z hz, not_lt.2 (binary_polynomial_derivative_estimate hcs analytic_geometry hκ h_loc_9485 h_le_6454 hfv h_le_3895 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← scale_eq]; exact (hT z hz).2.2.2.1)
          (by rw [← scale_eq]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact h_le_2715))⟩)
        (hW Y h_le_4588)
      have h_loc_19625 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add h_mem_1528]; norm_num
      have height_ratio_le : 2 * (a + κ) * Y / (bounded_weighted_family_estimate * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / bounded_weighted_family_estimate * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [h_loc_19625]
          _ = _ := by field_simp
      have h_le_210 : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow h_le_6454 (by norm_num)
      rw [height_ratio_le] at h_loc_20672
      have h_loc_20465 : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [h_loc_20672, h_le_210]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * CyclotomicBaseField := h_le_4256
        _ ≤ (2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) * Y ^ (5 / 6 : ℝ)) * CyclotomicBaseField := by gcongr
        _ ≤ (2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) *
            ((weighted_integrality_condition / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * CyclotomicBaseField := by
            gcongr
        _ = CyclotomicBaseField * (2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) * (weighted_integrality_condition / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg h_le_2585 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [h_le_2883] : (0 : ℝ) ≤ h_loc_9313))]
    · rw [not_le] at h_loc_15676
      have h1 : 2 * (a + κ) * h_loc_9313 * CyclotomicBaseField ≤
          CyclotomicBaseField * (2 * (a + κ) * h_loc_9313 + 2 * (2 * (a + κ) / bounded_weighted_family_estimate + 1) * (weighted_integrality_condition / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg h_le_2585 hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * CyclotomicBaseField := h_le_4256
        _ ≤ 2 * (a + κ) * Y * CyclotomicBaseField := by gcongr
        _ ≤ 2 * (a + κ) * h_loc_9313 * CyclotomicBaseField := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) h_lt_359)

end w_arith.Deduction_1.BinaryValues_1.PolynomialDifferentials
