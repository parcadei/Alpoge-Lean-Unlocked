import P.PolynomialAbsoluteValueCondition_M34000
import P.ValuationMulLtOneOfMem_M87814

section

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial w_arith.One w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

namespace polynomial_absolute_bound

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem abs_rat_le_one_of_not_dvd_den [CharZero L] (hC : polynomial_absolute_value_condition_1) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem abs_factorial_eq_one (hC : polynomial_absolute_value_condition_1) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

theorem rational_denominator_estimate [CharZero L] (hC : polynomial_absolute_value_condition_1) (hw : IsNonarchimedean w)
    (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {complex_linear_part_basis f : ℚ}
    (h_loc_7203 : ¬ q ∣ complex_linear_part_basis.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(complex_linear_part_basis : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (h_ne_28 : w (a₁ / a₀ - ρ * complex_linear_part_basis) < 1) (h_loc_10244 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have lie_103 : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos lie_103 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos lie_103 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * complex_linear_part_basis) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (complex_linear_part_basis - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have wed_100 : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (abs_rat_le_one_of_not_dvd_den w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact abs_rat_le_one_of_not_dvd_den w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have h_loc_19086 : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← h_loc_19086]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w hu h_ne_28) (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w wed_100 h_loc_10244)
      (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w hρ ?_)
    rw [mul_comm]
    exact absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w (hdiff complex_linear_part_basis f h_loc_7203 hf) hu'
  · refine ⟨complex_linear_part_basis, h_loc_7203, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w hu h_ne_28) (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w wed_100 h_loc_10244)
      (absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w hρ ?_)
    rcases hyx.lt_or_eq with hylt | h_loc_19086
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact absolute_polynomial_root_criterion.valuation_mul_lt_one_of_mem w (hdiff f complex_linear_part_basis hf h_loc_7203) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(complex_linear_part_basis : ℝ)) := by rw [← hy, ← ha, h_loc_19086, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow lie_103 hN.ne', Real.logb_rpow lie_103 hN.ne', neg_inj] at h
      have h' : f = complex_linear_part_basis := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end Values

end polynomial_absolute_bound

open polynomial_absolute_bound absolute_polynomial_root_criterion in
theorem polynomial_abs_bound_1 : polynomial_absolute_bound := by
  intro hC hB hU hT h_loc_10562 hP h2 blo_104 L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd qua_113 aev_102 x hx hx0
  have lie_103 : (0 : ℝ) < N := one_pos.trans hN
  have log_height_le_of_size_bound : ∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (qua_113 s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, h_le_1258⟩ := hP L w n g x hg hd log_height_le_of_size_bound hx
  have parabolic_automorphism_of_scale := monic_and_nat_degree_pred hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (witt_coordinate a - ρ * e) < 1 := fun ha0 =>
    ih _ parabolic_automorphism_of_scale.1 parabolic_automorphism_of_scale.2 (fun s hs => qua_113 s (transform_coeff_mem_recursive_coefficients_1 hs))
      (fun s hs => aev_102 s (transform_coeff_mem_recursive_coefficients_1 hs)) a (ha.resolve_left ha0) ha0
  have h_loc_1940 : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (witt_coordinate ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasse_deriv_eval_zero_eq_coeff] at hc0 ⊢
        obtain ⟨e, he1, intertwine_transformed_operator⟩ := aev_102 _ (coeff_mem_recursive_coefficients_1 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using intertwine_transformed_operator⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have parabolic_automorphism_and_mul_inv := transform_monic_and_degree n k g
        exact ih _ parabolic_automorphism_and_mul_inv.1 parabolic_automorphism_and_mul_inv.2 (fun s hs => qua_113 s (indexed_coeff_mem_recursive_coefficients_1 (by omega) hs))
          (fun s hs => aev_102 s (indexed_coeff_mem_recursive_coefficients_1 (by omega) hs)) _
              (h_le_1258 ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasse_deriv_nat_degree_of_monic hg hd, witt_coordinate]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with h_arg_2900
  have h_loc_24602 : x = a + y := by rw [h_arg_2900]; ring
  obtain ⟨hsum, h_loc_14253⟩ := hT L g a y (by rw [← h_loc_24602]; exact hx) hy1 hcz
  rw [hd] at hsum h_loc_14253
  have exi_115 : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨continuous_matrix_eq, h_loc_19712, hgx, h_le_8549, hco_100⟩ := h_loc_10562 L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [exi_115, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have h_le_8386 : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have h_loc_10640 : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hco_100 k, hasseDeriv_map, exi_115, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivative_eval_one_eq_sum h_le_8386]
    simp_rw [h_loc_10640]
  have h_mem_1659 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', h_loc_19712]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have h_le_6314 : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k h_le_8386 continuous_matrix_eq h_le_8549).2 hw
    rwa [abs_factorial_eq_one w hC hw hq hwq hnq, inv_one, one_mul, h_loc_10640, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (witt_coordinate ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := h_loc_1940 k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasse_deriv_nat_degree_of_monic hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk matrix_comparison_of_local_data => ⟨(he k hk matrix_comparison_of_local_data).1, (he k hk matrix_comparison_of_local_data).2.1⟩)
  have h_le_1371 : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (witt_coordinate ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk h_loc_8439
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul h_loc_8439)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul lie_103.le, ← Real.rpow_add lie_103]
    congr 1
    push_cast
    ring
  have h_loc_10244 := blo_104 L w q (n + 1) N ρ (witt_coordinate y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => witt_coordinate ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum h_mem_1659 h_le_6314 h_le_1371 h_loc_14253
  by_cases ha0 : a = 0
  · rw [h_loc_24602, ha0, zero_add]
    exact ⟨f, hf1, hf2, h_loc_10244⟩
  obtain ⟨complex_linear_part_basis, h_arg_1704, h_le_7591, h_arg_10882⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← h_loc_24602]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := rational_denominator_estimate w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) h_arg_1704 hf1 hyx' h_le_7591 hf2 h_arg_10882 h_loc_10244
  refine ⟨ex, h1, by rw [h_loc_24602, map_add]; exact h2, ?_⟩
  rw [witt_coordinate, h_loc_24602, map_add, map_add]
  exact h3

end w_arith.RelativeForm_1
