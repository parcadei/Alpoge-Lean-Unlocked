module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ComplexLogEstimate

theorem complex_scale_estimate {A A₁ h₁ CP x η h_arg_9828 : ℝ} {n eq eA h₀ : ℕ} (matrix_differential_eq : 4 ≤ A) (hA₁ : A₁ = 30 * A + 40)
    (hh₁ : A₁ ≤ h₁) (h_ne_zero_884 : 20 * A + 20 ≤ h₁) (h_le_822 : 1 ≤ CP) (h_le_4468 : 10 ^ 4 ≤ x) (hlt_103 : 0 < η)
    (hη : η ≤ x ^ (-h₁)) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (h_lt_325 : 0 ≤ Real.log x)
    (matrix_polynomial_data_1 : Real.log x ^ 6 ≤ x) (h_loc_6995 : 10 ^ 4 * (CP + 1) * Real.log x ^ 6 ≤ n)
    (heq : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3) (h_mem_1801 : eA ≤ eq)
    (h_le_4890 : x ^ (2 * A + 2) < 2 ^ h₀) (h_le_638 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hε0 : 0 ≤ h_arg_9828) (hε : h_arg_9828 ≤ (n : ℝ) ^ (-3 : ℝ) + x ^ (-(A₁ / 3))) :
    (h_arg_9828 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) ≤ 1 / 2 ∧
    (2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀)) * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) + 3 * η ≤ x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
  have h_loc_6029 : ∀ a : ℝ, 0 ≤ x ^ a := fun a => Real.rpow_nonneg hx0.le a
  have xle : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have h_loc_24134 : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have h_mem_2192 : x ^ (-1 : ℝ) ≤ 1 / 10 ^ 4 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_le_4468
  have key : ∀ c : ℝ, c ≤ -A - 1 → x ^ c ≤ x ^ (-A) / 10 ^ 4 := by
    intro c hc
    calc x ^ c ≤ x ^ (-A + -1) := xle _ _ (by linarith)
      _ = x ^ (-A) * x ^ (-1 : ℝ) := (h_loc_24134 _ _).symm
      _ ≤ x ^ (-A) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left h_mem_2192 (h_loc_6029 _)
      _ = x ^ (-A) / 10 ^ 4 := by ring
  have mem_base_of_mem_dvr_localizations : x ^ (-A) ≤ 1 := (xle _ _ (by linarith)).trans_eq (Real.rpow_zero x)
  have exc_101 : 0 ≤ x ^ (-A) := h_loc_6029 _
  have coefficient_norm_4 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have h_le_2132 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ coefficient_norm_4
  have h_le_5347 : 10 ^ 4 * Real.log x ^ 6 ≤ n := by
    nlinarith only [h_loc_6995, mul_nonneg (by linarith : (0 : ℝ) ≤ CP) (by positivity : (0 : ℝ) ≤ Real.log x ^ 6)]
  have h_le_7158 : CP ≤ x / 10 ^ 4 := by
    nlinarith only [h_loc_6995, hnx, mul_le_mul_of_nonneg_left h_le_2132 (by linarith : (0 : ℝ) ≤ CP + 1)]
  have heq2 : (eq : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    calc (eq : ℝ) ^ 2 = (eq : ℝ) * eq := sq _
      _ ≤ (2 * n * Real.log x ^ 3) * (2 * n * Real.log x ^ 3) :=
          mul_self_le_mul_self (Nat.cast_nonneg _) heq
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h_le_3152 : Real.sqrt η ≤ x ^ (-(A₁ / 2)) := by
    have h_loc_21736 : η ≤ x ^ (-(A₁ / 2)) * x ^ (-(A₁ / 2)) := by
      rw [h_loc_24134]; exact hη.trans (xle _ _ (by linarith))
    exact (Real.sqrt_le_sqrt h_loc_21736).trans_eq (Real.sqrt_mul_self (h_loc_6029 _))
  have h_le_1393 : Real.sqrt η ≤ x ^ (-(A₁ / 4)) := h_le_3152.trans (xle _ _ (by linarith))
  have hB : CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η) ≤
      (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
    calc CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)
        ≤ (x / 10 ^ 4) * x * (3 * x ^ (-(A₁ / 4))) :=
          mul_le_mul (mul_le_mul h_le_7158 hnx form_nonneg_of_mem.le (div_nonneg hx0.le (by norm_num))) (by linarith)
            (add_nonneg (add_nonneg (h_loc_6029 _) (h_loc_6029 _)) (Real.sqrt_nonneg _))
            (mul_nonneg (div_nonneg hx0.le (by norm_num)) hx0.le)
      _ = 3 / 10 ^ 4 * (x ^ (2 : ℝ) * x ^ (-(A₁ / 4))) := by rw [Real.rpow_two]; ring
      _ = 3 / 10 ^ 4 * x ^ ((2 : ℝ) + -(A₁ / 4)) := by rw [h_loc_24134]
      _ ≤ 3 / 10 ^ 4 * (x ^ (-3 * A - 2) * x ^ (-3 * A - 2)) := by
          rw [h_loc_24134]; exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
      _ ≤ (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
          nlinarith only [mul_nonneg (h_loc_6029 (-3 * A - 2)) (h_loc_6029 (-3 * A - 2))]
  have h_loc_14590 : Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-3 * A - 2) / 16 :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul_self (div_nonneg (h_loc_6029 _) (by norm_num)))
  have pol_110 : (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η))
        ≤ (2 * x ^ (2 * A + 2)) * (x ^ (-3 * A - 2) / 16) :=
          mul_le_mul h_le_638 h_loc_14590 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_loc_6029 _))
      _ = (x ^ (2 * A + 2) * x ^ (-3 * A - 2)) / 8 := by ring
      _ = x ^ (-A) / 8 := by rw [h_loc_24134, show 2 * A + 2 + (-3 * A - 2) = -A by ring]
  have polynomial_relation_iff : (2 : ℝ) ^ h₀ * η ≤ x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * η ≤ (2 * x ^ (2 * A + 2)) * x ^ (-h₁) :=
          mul_le_mul h_le_638 hη hlt_103.le (mul_nonneg (by norm_num) (h_loc_6029 _))
      _ = 2 * x ^ (2 * A + 2 + -h₁) := by rw [mul_assoc, h_loc_24134]
      _ ≤ 2 * (x ^ (-A) / 10 ^ 4) := by
          exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (by norm_num)
      _ ≤ x ^ (-A) / 8 := by linarith
  have combined_bound_eq : Real.sqrt (n / 2 ^ h₀) ≤ x ^ (-A) / 8 := by
    have hp : (0 : ℝ) < 2 ^ h₀ := by positivity
    have e : x ^ (-A) * x ^ (-A) * x ^ (2 * A + 2) = x ^ 2 := by
      rw [h_loc_24134, h_loc_24134, show -A + -A + (2 * A + 2) = (2 : ℝ) by ring, Real.rpow_two]
    have h_loc_21736 : (n : ℝ) / 2 ^ h₀ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) := by
      rw [div_le_iff₀ hp]
      calc (n : ℝ) ≤ x := hnx
        _ ≤ x ^ 2 / 64 := by nlinarith only [mul_le_mul_of_nonneg_left h_le_4468 hx0.le, h_le_4468]
        _ = (x ^ (-A) / 8) * (x ^ (-A) / 8) * x ^ (2 * A + 2) := by rw [← e]; ring
        _ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) * 2 ^ h₀ :=
            mul_le_mul_of_nonneg_left h_le_4890.le
              (mul_nonneg (div_nonneg exc_101 (by norm_num)) (div_nonneg exc_101 (by norm_num)))
    exact (Real.sqrt_le_sqrt h_loc_21736).trans_eq (Real.sqrt_mul_self (div_nonneg exc_101 (by norm_num)))
  have hQ : (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) ≤ 3 * x ^ (-A) / 8 := by
    rw [mul_add]; linarith only [pol_110, polynomial_relation_iff, combined_bound_eq]
  have h_ne_zero_368 : 0 ≤ (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) hlt_103.le)) (Real.sqrt_nonneg _)
  have hyL : x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ 1 / 10 ^ 4 := by
    calc x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ x ^ (-(A₁ / 3)) * x * x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx (h_loc_6029 _)) matrix_polynomial_data_1 (by positivity)
            (mul_nonneg (h_loc_6029 _) hx0.le)
      _ = x ^ (-(A₁ / 3) + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
      _ ≤ x ^ (-A) / 10 ^ 4 := key _ (by linarith)
      _ ≤ 1 / 10 ^ 4 := by linarith
  have hn3 : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg form_nonneg_of_mem.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero 3 form_nonneg_of_mem.ne')
  have hs : h_arg_9828 + Real.sqrt η ≤ (n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3)) := by
    have : Real.sqrt η ≤ x ^ (-(A₁ / 3)) := h_le_3152.trans (xle _ _ (by linarith))
    linarith
  have scaled_corrections_mem_valuation_subring : (h_arg_9828 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hs0 : 0 ≤ h_arg_9828 + Real.sqrt η := add_nonneg hε0 (Real.sqrt_nonneg _)
    have hK : 0 ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by positivity
    calc (h_arg_9828 + Real.sqrt η) * n * (eq : ℝ) ^ 2
        ≤ (h_arg_9828 + Real.sqrt η) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left heq2 (mul_nonneg hs0 form_nonneg_of_mem.le)
      _ = (h_arg_9828 + Real.sqrt η) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) := by ring
      _ ≤ ((n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3))) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) :=
          mul_le_mul_of_nonneg_right hs hK
      _ = 4 * Real.log x ^ 6 * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3) +
            8 * (x ^ (-(A₁ / 3)) * n * Real.log x ^ 6) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := by
          rw [hn3]
          have h_loc_9582 := mul_le_mul_of_nonneg_right hyL (sq_nonneg (n : ℝ))
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left form_nonneg_of_mem.le h_loc_6540
          linarith only [h_loc_9582, hnn, h_le_5347]
  have finite_place_chordal_distance_properties : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 * x ^ (-A) / 8 →
      Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro Q h_loc_2149 hQ'
    have exc_100 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hlo_200 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have h_loc_23006 : (eA : ℝ) * Real.log 2 ≤ eq :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) exc_100).trans (by exact_mod_cast h_mem_1801)
    have h_loc_11560 : ((eA : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
      calc ((eA : ℝ) * Real.log 2) ^ 2 = ((eA : ℝ) * Real.log 2) * ((eA : ℝ) * Real.log 2) := sq _
        _ ≤ (eq : ℝ) * eq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) hlo_200) h_loc_23006
        _ = (eq : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := heq2
    have e2 : x ^ (-A) * x * x = x ^ (-A + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    have h_le_6495 : Q * n * Real.log x ^ 6 ≤ 3 / 8 * (1 / 10 ^ 4) := by
      calc Q * n * Real.log x ^ 6 ≤ (3 * x ^ (-A) / 8) * x * x :=
            mul_le_mul (mul_le_mul hQ' hnx form_nonneg_of_mem.le (by linarith)) matrix_polynomial_data_1 (by positivity)
              (mul_nonneg (by linarith) hx0.le)
        _ = 3 / 8 * (x ^ (-A) * x * x) := by ring
        _ = 3 / 8 * x ^ (-A + 2) := by rw [e2]
        _ ≤ 3 / 8 * x ^ (-1 : ℝ) := by
            exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
        _ ≤ 3 / 8 * (1 / 10 ^ 4) := by
            exact mul_le_mul_of_nonneg_left h_mem_2192 (by norm_num)
    calc Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ Q * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left h_loc_11560 (mul_nonneg h_loc_2149 form_nonneg_of_mem.le)
      _ ≤ (n : ℝ) ^ 2 := by
          have h_loc_9582 := mul_le_mul_of_nonneg_right h_le_6495 (sq_nonneg (n : ℝ))
          linarith only [h_loc_9582, sq_nonneg (n : ℝ)]
  have h_le_8252 : 3 * η ≤ 3 * (x ^ (-A) / 10 ^ 4) := by
    have := key (-h₁) (by linarith); linarith
  exact ⟨scaled_corrections_mem_valuation_subring, by linarith only [hQ, mem_base_of_mem_dvr_localizations], finite_place_chordal_distance_properties _ h_ne_zero_368 hQ, by linarith only [hQ, h_le_8252, exc_101]⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ComplexLogEstimate
