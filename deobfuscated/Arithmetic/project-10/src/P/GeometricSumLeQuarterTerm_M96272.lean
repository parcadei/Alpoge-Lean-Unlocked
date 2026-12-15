import P.CountingScaleBoundsOfCardBounds_M54505
import P.PolynomialGrowthLePower_M06750

namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open Sized_1 (nonarchimedean_quartic_le polynomial_growth_le_power uniform_power_bound diagonal_degree_weight_le_pow)

theorem polynomial_bound_lt_pow_three (a : ℕ) :
    4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) < 20 * (a + 1) ^ 4 := by
  have : 20 * (a + 1) ^ 4 = 4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) +
    (4 * a ^ 4 + 24 * a ^ 3 + 92 * a ^ 2 + 60 * a + 5) := by ring
  omega

theorem geometric_sum_le_quarter_term (a : ℕ) :
    a + ((a + (4 * a + 15) * a + 1) * a + 2) + (a * a + 10) + (4 * a + 8) ≤ 20 * (a + 1) ^ 4 := by
  have : 20 * (a + 1) ^ 4 = a + ((a + (4 * a + 15) * a + 1) * a + 2) + (a * a + 10) + (4 * a + 8) +
    (20 * a ^ 4 + 76 * a ^ 3 + 103 * a ^ 2 + 74 * a) := by ring
  omega

theorem complexity_le_power_bound {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) (hak : a ≤ k) :
    MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n (polynomial_size_bound_5 k s) ≤ (2 * k + 2) ^ (a + (4 * a + 15) * a) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ a :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * polynomial_size_bound_5 k s ≤ (2 * k + 2) ^ (4 * a + 14) := by
    rw [polynomial_size_bound_eq k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * a + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (polynomial_growth_le_power hk hs))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * polynomial_size_bound_5 k s + 1 ≤ (2 * k + 2) ^ (4 * a + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * a + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * a + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * a + 15 = 4 * a + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ ((Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right (by positivity) hn))

theorem representation_size_le_power_bound {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) (hak : a ≤ k) :
    Real.log ((chart_repr_eventually_eq_comp d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (a * a + 4) : ℕ) : ℝ) := by
  have hg := uniform_power_bound hk hs hd hn
  have hG : (4 * a + 14) * 3 ^ (a * a) + 2 ≤ (2 * k + 2) ^ (a * a + 3) := by
    have h1 : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * a + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (a * a) * (4 * a + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (a * a) * (2 * k + 2) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * a + 14) * 3 ^ (a * a) = G at hg hG
  have h₁ : (chart_repr_eventually_eq_comp d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((chart_repr_eventually_eq_comp d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show a * a + 4 = a * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem level_operator_size_bound [Pol_100] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (form_nonneg_of_mem : 0 < n) (hn : n ≤ a) (hs : s ≤ a)
    (hak : a ≤ k) (hR : Pol_100.sz k = (2 * k + 2) ^ E) (hE : 20 * (a + 1) ^ 4 ≤ E)
    (h_le_8100 : max_101 ι n s k ≤ MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)) : CountingScaleBounds ι κ φ n s k := by
  have ha : 1 ≤ a := le_trans form_nonneg_of_mem hn
  have hk : 1 ≤ k := ha.trans hak
  have q := nonarchimedean_quartic_le k
  have hX := polynomial_growth_le_power hk hs
  have hg := h_le_8100.trans (complexity_le_power_bound hk hs hι hn hak)
  have hw := (geometric_sum_le_quarter_term a).trans hE
  have he := (polynomial_bound_lt_pow_three a).trans_le hE
  clear hE h_le_8100
  generalize a + (4 * a + 15) * a = G at hg hw
  have h_le_2568 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ Pol_100.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : max_101 ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (two_le_growth_factor k s hk))
  have h_loc_7209 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs.trans hak, transform_pos k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) ≤ period_point_functional k s / 2 := by
      rw [complexity_factor_eq_reciprocal k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_lt_565 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) := by exact_mod_cast h_loc_7209
      linarith
    have hc := Nat.mul_le_mul_left (4 * a + 11 + 1) (ConstantTuple_1.card_relation_term_le_2 hι hκ hφ hn hs)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (diagonal_degree_weight_le_pow hk hs) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [complexity_factor_eq_reciprocal k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_lt_565]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ Pol_100.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (h_loc_7209.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have exh_100 := representation_size_le_power_bound hk hs     hι hn hak
    have heq : assemble_modular_levels k / k * (Pol_100.sz k : ℝ) = (Pol_100.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold assemble_modular_levels; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (a * a + 4) ≤ (2 * k + 2) ^ (a * a + 4 + 1) := by
      rw [pow_succ' _ (a * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (a * a + 4) + 2) * (12 * k ^ 3) ≤ Pol_100.sz k := by
      have h4 := four (a * a + 4 +    1)
      have h1 := one (a * a + 4 +     1)
      refine le_trans ?_ (up (e :=    a * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (a * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (a * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤ Pol_100.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ a :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
    have h₂ : (max_101 ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := a + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ a]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

theorem finite_cardinality_condition_holds_1 : counting_scale_bounds_of_card_bounds := fun ι _ _ _ _ _ n s a k hι hκ hφ form_nonneg_of_mem hn hs hak =>
  letI := polynomial_size_bounds_1 a
  level_operator_size_bound hι hκ hφ form_nonneg_of_mem hn hs hak (E := 20 * (a + 1) ^ 4) rfl le_rfl
    (min_le_left (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)) (fueter_polya_parameter_bound (Fintype.card ι) n (polynomial_size_bound_5 k s)))

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
