module
public import P.PrimeDegreeCutoff_M24121

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real WeierstrassCurve

private theorem weierstrass_height_pos_1 (A B : ℤ) : 0 < weierstrass_height_1 A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem log_coeff_max_le_height (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ weierstrass_height_1 A B := by
  unfold weierstrass_height_1
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem rational_integer_of_square_integer {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem equation_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (curve_of_invariants A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [curve_of_invariants] using h'

private theorem naive_height_integral_point {A B X : ℤ} {y : ℚ}
    (h : (curve_of_invariants A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : weierstrass_model A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem binary_map_height_le_weierstrass_multiple {c : ℕ} {C : ℝ} (hc : polynomial_bound_at_constant c)
    (hC : uniform_weierstrass_estimate_1 C) {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) (Q : weierstrass_model A B)
    (hQ : has_integral_x Q) :
    binary_map_height Q ≤ ((c : ℝ) + C) * weierstrass_height_1 A B := by
  have h_loc_8553 := (abs_le.1 (hC A B hD Q)).2
  have h_loc_17151 : Q.naiveHeight ≤ (c : ℝ) * weierstrass_height_1 A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := rational_integer_of_square_integer (m := X ^ 3 + A * X + B)
        (by rw [equation_of_nonsingular h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast equation_of_nonsingular h
      rw [naive_height_integral_point]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * weierstrass_height_1 A B :=
          mul_le_mul_of_nonneg_left (log_coeff_max_le_height A B) (Nat.cast_nonneg _)
  linarith

theorem polynomial_prime_condition_11 : prime_polynomial_growth_condition := by
  intro c D hH h_loc_17484 h_arg_9440 hHL A B hD hR P hP n hn
  obtain ⟨hc, h_loc_21733⟩ := h_arg_9440
  have hlt_101 : (0 : ℝ) < D := one_div_pos.mp hc
  have blo_104 := weierstrass_height_pos_1 A B
  have h1 := h_loc_21733 A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := binary_map_height_le_weierstrass_multiple hHL h_loc_17484 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * weierstrass_height_1 A B ≤
      ((c : ℝ) + weierstrass_bound) * weierstrass_height_1 A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * weierstrass_height_1 A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * weierstrass_height_1 A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * binary_map_height P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = binary_map_height (n • P) := h2.symm
      _ ≤ ((c : ℝ) + weierstrass_bound) * weierstrass_height_1 A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + weierstrass_bound) * D := by
    have abv_100 := le_of_mul_le_mul_right h4 blo_104
    rwa [← div_eq_mul_one_div, div_le_iff₀ hlt_101] at abv_100
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have hlo_156 : (n.natAbs : ℝ) ≤ (((c + weierstrass_bound) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlo_156

end Corollaries_1
