module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open AbcStatement_1 Real Module MvPolynomial

namespace derivative_norm_lower_bound

private theorem sum_abs_coeff_eq_tuple_height {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (tuple_height P : ℝ) := by
  simp [tuple_height, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem log_nat_le {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem torsion_coordinate_dichotomy {p : ℕ} (Λ : PeriodPair) (i : prime_coefficient_space p) :
    torsion_weierstrass_value Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      torsion_weierstrass_value Λ i = Λ.weierstrassP (torsion_period_value Λ h a) ∨
        torsion_weierstrass_value Λ i = Λ.derivWeierstrassP (torsion_period_value Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end derivative_norm_lower_bound

open derivative_norm_lower_bound in
theorem derivative_norm_lower_bound_1 : derivative_norm_lower_bound := by
  intro h_loc_1631 h_arg_7951 h_loc_15349 h_loc_7044 h_arg_4782 h_loc_20711 p _ L _ j Λ A N T S b a k hp h_loc_10644 h_loc_19729 hN hT hS hb ha hk
  choose Q hQ using h_loc_1631
  have h_loc_14253 := h_loc_15349 p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := h_arg_4782 p L j Λ A Q N S b a k h_loc_19729 hS
  rw [h_loc_14253, ← hγ]
  by_cases h_ne_zero_669 : γ = 0
  · left
    simp [h_ne_zero_669]
  right
  set l := eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p with hl
  have hei_109 := (h_arg_7951 p L j Λ A l hp h_loc_10644 h_loc_19729 rfl).2.2 (prime_coefficient_space p) (residue_auxiliary_polynomial Q S b a k)
    (torsion_weierstrass_value Λ) γ (torsion_coordinate_dichotomy Λ) hγ h_ne_zero_669
  obtain ⟨exists_weighted_homogeneous_monic_relation, hlen⟩ := h_loc_7044 p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have pol_110 : 1 ≤ T := by omega
  have h_loc_19600 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := h_loc_20711 (finrank ℚ L) p T (ht j) (by omega) pol_110 hT h_loc_19600
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlo_200 : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, eval_weighted_homogeneous_scale]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have h_le_8034 : (1 : ℝ) ≤ T := by exact_mod_cast pol_110
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have exh_100 : Real.log (∑ m ∈ (residue_auxiliary_polynomial Q S b a k).support,
      |((residue_auxiliary_polynomial Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [sum_abs_coeff_eq_tuple_height]
    exact log_nat_le hB (by exact_mod_cast hlen)
  have h_le_2070 : ((residue_auxiliary_polynomial Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (residue_auxiliary_polynomial Q S b a k).support,
      |((residue_auxiliary_polynomial Q S b a k).coeff m : ℝ)|) + l / 10 * (residue_auxiliary_polynomial Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left h_le_2070 (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : Algebraic_1) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast h_ne_zero_669
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : Algebraic_1) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : Algebraic_1) : ℂ)‖ := Real.exp_log hpos

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
