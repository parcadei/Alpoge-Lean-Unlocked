module
public import P.GaloisNumberFieldCondition_M71675
public import P.ExistsUniformFlatModelConstants_M56340
public import P.WeightedPrimeScaleDifferenceBound_M94366
public import P.GaloisPrimeWeightCondition_M48539

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1

open Real Filter

theorem card_basis_eq_card_galois {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) :
    (Fintype.card w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
  have h1 := Module.finrank_eq_card_basis w.ω
  rw [NumberField.RingOfIntegers.rank] at h1
  have h2 := IsGalois.card_aut_eq_finrank ℚ L
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), h2, ← h1]

theorem prime_measure_of_galois (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : galois_field_estimate L := by
  unfold galois_field_estimate shift_set_condition
  intro hW hH h_le_1259 hC hR h_arg_4541 δ hδ hδ2
  obtain ⟨c, c', block_matrix_complexity_bound, cH, hc, C, h_le_13⟩ := exists_uniform_flat_model_constants L hH h_le_1259 hC hR h_arg_4541
  obtain ⟨A, hA1, hP⟩ := eventually_exceptional_prime_bound L hW c c' block_matrix_complexity_bound cH hc
  refine ⟨(A : ℝ), by exact_mod_cast hA1, fun B => ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hD
  have hb : 0 < 1 / 2 - δ := by linarith
  have exh_100 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).bound one_pos
  have h12 := (tendsto_rpow_atTop hb).eventually_ge_atTop 12
  have h_loc_10225 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (2 * A - 1))
  refine ⟨|C| * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [exh_100, h12, h_loc_10225, eventually_ge_atTop (max (Real.exp 1) ((m₀ : ℝ) ^ 2)),
    eventually_ge_atTop (4 : ℝ)] with x hxl hx12 h_le_6399 hx h_le_4468
  intro q hq hlo_100 h_loc_18040 σ
  have he1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have h_loc_18813 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) he1
  have hx0 : 0 < x := by linarith
  have h_le_6564 : 1 ≤ log x := by rw [Real.le_log_iff_exp_le hx0]; exact he1
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx1
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  have hsr : √x = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have eval2_smul_of_is_homogeneous : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have det_eq_weight_two_minor : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_le_4468
  have h_le_8669 : (m : ℝ) ≤ x := by nlinarith
  have h_le_765 : (m : ℝ) ≤ 2 * √x := by linarith
  have h_le_5121 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_le_1495 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_loc_18813
    exact_mod_cast h.trans eval2_smul_of_is_homogeneous
  have hqp : q.Prime := hq.1
  let q₀ : Nat.Primes := ⟨q, hqp⟩
  have hq₀ : ((q₀ : ℕ) : ℝ) = (q : ℝ) := rfl
  have rat_norm_inv_two_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have tan_101 : (0 : ℝ) ≤ q := by linarith
  have hxA : x ^ (A : ℝ) = √x ^ (2 * A) := by
    rw [Real.rpow_natCast, pow_mul, sq_sqrt hx0.le]
  have hlo : (m : ℝ) ^ (2 * A - 1) ≤ q₀ := by
    rw [hq₀]
    refine le_trans ?_ (le_trans (le_of_eq hxA.symm) hlo_100)
    have hA' : 2 * A = (2 * A - 1) + 1 := by omega
    calc (m : ℝ) ^ (2 * A - 1) ≤ (2 * √x) ^ (2 * A - 1) := pow_le_pow_left₀ hm0.le h_le_765 _
      _ = (2 : ℝ) ^ (2 * A - 1) * √x ^ (2 * A - 1) := mul_pow _ _ _
      _ ≤ √x * √x ^ (2 * A - 1) :=
          mul_le_mul_of_nonneg_right (hsr ▸ h_le_6399) (pow_nonneg hs0 _)
      _ = √x ^ (2 * A) := by rw [← pow_succ', ← hA']
  have hxB : x ^ B ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by
    calc x ^ B ≤ x ^ ((⌈B⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil B)
      _ = x ^ ⌈B⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ 2) ^ ⌈B⌉₊ := pow_le_pow_left₀ hx0.le h_le_5121 _
      _ = (m : ℝ) ^ (2 * ⌈B⌉₊) := (pow_mul _ _ _).symm
  have hhi : (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by rw [hq₀]; exact h_loc_18040.trans hxB
  obtain ⟨w, P, h_arg_4644⟩ := hm₀ m h_le_1495 q₀ hq hlo hhi
  have hw1 : (q : ℝ) * (1 - 6 / (m : ℝ)) ≤ Real.exp (P.Lp * P.g.η) := P.exp_scale_bounds.1
  have exists_norm_reduction : Real.exp (P.Lp * P.g.η) ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) := P.exp_scale_bounds.2
  have hxd : x * x ^ (-δ) = x ^ (1 / 2 - δ) * √x := by
    rw [hsr, ← rpow_add hx0, show (1 : ℝ) / 2 - δ + 1 / 2 = 1 + -δ by ring, rpow_add hx0, rpow_one]
  have abv_100 : (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 6 * m) := by
    field_simp
  have h4 : (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 4 * m) := by
    field_simp
  have h_loc_24478 : ((m : ℝ) - √x) * ((m : ℝ) + √x) ≤ 1 * ((m : ℝ) + √x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_1907 : (m : ℝ) ^ 2 - 4 * m ≤ x := by nlinarith
  have h_loc_20933 : x - x * x ^ (-δ) ≤ (m : ℝ) ^ 2 - 6 * m := by
    rw [hxd]
    have h_lt_1226 : 12 * √x ≤ x ^ (1 / 2 - δ) * √x := mul_le_mul_of_nonneg_right hx12 hs0
    linarith
  have h_loc_4447 : ((q : ℝ) * x) ^ 2 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg tan_101 hx0.le) (mul_le_mul_of_nonneg_left h_le_5121 tan_101) 2
  refine ⟨((q : ℝ) * (m : ℝ) ^ 2) ^ 2, h_loc_4447, Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2, ?_, ?_, ?_⟩
  · calc (q : ℝ) * x * (1 - x ^ (-δ)) = q * (x - x * x ^ (-δ)) := by ring
      _ ≤ q * ((m : ℝ) ^ 2 - 6 * m) := mul_le_mul_of_nonneg_left h_loc_20933 tan_101
      _ = (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 := abv_100.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  · calc Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right exists_norm_reduction (sq_nonneg _)
      _ = q * ((m : ℝ) ^ 2 - 4 * m) := h4
      _ ≤ q * x := mul_le_mul_of_nonneg_left h_le_1907 tan_101
  have h_loc_20222 : ∀ p, 0 ≤ galois_prime_weight L σ p ∧ galois_prime_weight L σ p ≤ 1 := fun p =>
    ⟨(com_125.galois_prime_weight_condition L).1 σ p,
      le_trans (Finset.single_le_sum (fun c _ => (com_125.galois_prime_weight_condition L).1 c p) (Finset.mem_univ σ))
        ((com_125.galois_prime_weight_condition L).2.1 p)⟩
  have map_zeta_ratio : 1 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ (q : ℝ) * (m : ℝ) ^ 2 := mul_le_mul rat_norm_inv_two_le_one (one_le_pow₀ hm1) zero_le_one tan_101
    exact one_le_pow₀ h1
  have homogeneous_component_mem_move := weighted_prime_scale_difference_bound_1 (x' := Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2) h_loc_20222 hx1 eval2_smul_of_is_homogeneous hms map_zeta_ratio
  have hat : ∑ p ∈ Finset.Iic ⌊((q : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, galois_prime_weight L σ p * Real.log p *
          (prime_scale_1 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            prime_scale_1 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q + C * P.ℓ ^ (2 * c + 8) / m := h_le_13 w m q₀ P σ
  rw [card_basis_eq_card_galois w] at hat
  have h_le_7047 : 2 ≤ P.ℓ := P.two_le_level
  have h_le_2774 : 0 ≤ P.ℓ ^ (2 * c + 8) := pow_nonneg (by linarith) _
  have h_loc_16959 : P.ℓ ≤ |D| * log x :=
    h_arg_4644.trans (mul_le_mul (le_abs_self D) (log_le_log hm0 h_le_8669) (log_nonneg hm1) (abs_nonneg D))
  have hL : log x ^ (2 * c + 8) ≤ x ^ (1 / 2 - δ) := by
    have h_le_2154 : 0 ≤ log x := by linarith
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg h_le_2154 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have ten_101 : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 8) ≤ (|D| * log x) ^ (2 * c + 8) := pow_le_pow_left₀ (by linarith) h_loc_16959 _
      _ = |D| ^ (2 * c + 8) * log x ^ (2 * c + 8) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hsplit : ∀ a : ℝ, a * x ^ (1 / 2 - δ) / √x = a * x ^ (-δ) := by
    intro a
    rw [hsr, mul_div_assoc, ← rpow_sub hx0, show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
  have h_ne_zero_1215 : 0 < √x := by linarith
  have number_field_polynomial_4 : C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by
    calc C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * P.ℓ ^ (2 * c + 8) / √x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h_le_2774) hm0.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) h_le_2774) h_ne_zero_1215 eval2_smul_of_is_homogeneous)
      _ ≤ |C| * (|D| ^ (2 * c + 8) * x ^ (1 / 2 - δ)) / √x := by gcongr
      _ = |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by rw [← mul_assoc, hsplit]
  have hqm : (q : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := h_loc_18040.trans hxB
  have h_loc_17006 : log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ (4 * ⌈B⌉₊ + 4) * log x := by
    have h_le_6929 : ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by
      calc ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) ^ (2 * ⌈B⌉₊) * (m : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg _)) 2
        _ = (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by ring
    calc log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ log ((m : ℝ) ^ (4 * ⌈B⌉₊ + 4)) :=
          log_le_log (by linarith) h_le_6929
      _ = (4 * ⌈B⌉₊ + 4) * log m := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (4 * ⌈B⌉₊ + 4) * log x := mul_le_mul_of_nonneg_left (log_le_log hm0 h_le_8669) (by positivity)
  have h_loc_4966 : log x ≤ x ^ (1 / 2 - δ) := (le_self_pow₀ h_le_6564 (by omega)).trans hL
  have double_block_equiv_1 : 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := by
    calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
          24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) / √x := by
          refine div_le_div_of_nonneg_right ?_ hs0
          have hB0 : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
          have hb' : (8 * (⌈B⌉₊ : ℝ) + 10) * log x = 2 * ((4 * ⌈B⌉₊ + 4) * log x) + 2 * log x := by ring
          have ha : 2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2 ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * log x := by
            rw [hb']
            linarith
          have hb2 : (8 * (⌈B⌉₊ : ℝ) + 10) * log x ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_left h_loc_4966 (by positivity)
          calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) ≤
                24 * ((8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ)) := by linarith
            _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) := by ring
      _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := hsplit _
  linarith

end com_125.Field.Quantitative_1
