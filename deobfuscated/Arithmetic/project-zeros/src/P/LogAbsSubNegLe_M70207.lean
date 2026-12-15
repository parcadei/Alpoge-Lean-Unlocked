module

public import P.WeightedNormMulLe_M04716

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

private lemma sum_le_telescoping {g F : ℕ → ℝ} (h : ∀ r, g (r + 1) ≤ F r - F (r + 1)) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), g r ≤ g 0 + F 0 - F R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have := h R
    linarith

private lemma div_le_log_sub_log {x Δ : ℝ} (hx : 0 < x) (hΔ : 0 ≤ Δ) :
    Δ / (x + Δ) ≤ Real.log (x + Δ) - Real.log x := by
  have hy : 0 < x + Δ := by linarith
  rw [← Real.log_div hy.ne' hx.ne']
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  calc Δ / (x + Δ) = 1 - x / (x + Δ) := by
        rw [eq_sub_iff_add_eq, ← add_div, add_comm Δ x, div_self hy.ne']
    _ ≤ _ := h

private lemma log_abs_sub_neg_le {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (R : ℕ) (hRT : (R : ℝ) * Δ ≤ T) :
    Real.log (u0 + R * Δ) - Real.log u0 ≤ Real.log (1 + T / u0) := by
  have hx : 0 < u0 + R * Δ := by positivity
  rw [← Real.log_div hx.ne' hu0.ne']
  refine Real.log_le_log (div_pos hx hu0) ?_
  rw [add_div, div_self hu0.ne']
  gcongr

theorem sum_inverse_square_mesh_le {u0 Δ : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (R : ℕ) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 ≤ Δ + u0 := by
  cases R with
  | zero => simp; linarith
  | succ R =>
    have exists_square_parameter_configuration : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ^ 2 ≤
        u0 ^ 2 / (u0 + (r : ℝ) * Δ) - u0 ^ 2 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have hxy : 0 < u0 + (r : ℝ) * Δ + Δ := by linarith
      have e : u0 ^ 2 / (u0 + (r : ℝ) * Δ) - u0 ^ 2 / (u0 + (r : ℝ) * Δ + Δ) -
          Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) ^ 2 =
          u0 ^ 2 * Δ ^ 2 / ((u0 + (r : ℝ) * Δ) * (u0 + (r : ℝ) * Δ + Δ) ^ 2) := by
        field_simp
        ring
      have : 0 ≤ u0 ^ 2 * Δ ^ 2 / ((u0 + (r : ℝ) * Δ) * (u0 + (r : ℝ) * Δ + Δ) ^ 2) := by
        positivity
      linarith
    have key := sum_le_telescoping (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)) ^ 2)
      (F := fun r : ℕ => u0 ^ 2 / (u0 + r * Δ)) exists_square_parameter_configuration R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) ^ 2 = Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', one_pow, mul_one]
    have hF0 : u0 ^ 2 / (u0 + ((0 : ℕ) : ℝ) * Δ) = u0 := by
      rw [Nat.cast_zero, zero_mul, add_zero, sq, mul_div_assoc, div_self hu0.ne', mul_one]
    have hne_107 : 0 ≤ u0 ^ 2 / (u0 + (R : ℝ) * Δ) := by positivity
    linarith

theorem sum_reciprocal_mesh_le {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (hT : 0 ≤ T) {R : ℕ}
    (hRT : ((R : ℝ) - 1) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 * (u0 + r * Δ) ≤
      u0 * Δ + u0 ^ 2 * Real.log (1 + T / u0) := by
  have exh_100 : 0 ≤ Real.log (1 + T / u0) := Real.log_nonneg (by
    have : 0 ≤ T / u0 := by positivity
    linarith)
  cases R with
  | zero => simp; positivity
  | succ R =>
    have h_loc_3326 : (R : ℝ) * Δ ≤ T := by push_cast at hRT; linarith
    have exists_square_parameter_configuration : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ^ 2 *
        (u0 + ((r + 1 : ℕ) : ℝ) * Δ) ≤
        -(u0 ^ 2 * Real.log (u0 + (r : ℝ) * Δ)) -
          -(u0 ^ 2 * Real.log (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have hxy : 0 < u0 + (r : ℝ) * Δ + Δ := by linarith
      have e : Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) ^ 2 * (u0 + (r : ℝ) * Δ + Δ) =
          u0 ^ 2 * (Δ / (u0 + (r : ℝ) * Δ + Δ)) := by
        field_simp
      rw [e]
      have h := mul_le_mul_of_nonneg_left (div_le_log_sub_log hx hΔ.le) (sq_nonneg u0)
      linarith
    have key := sum_le_telescoping
      (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)) ^ 2 * (u0 + r * Δ))
      (F := fun r : ℕ => -(u0 ^ 2 * Real.log (u0 + r * Δ))) exists_square_parameter_configuration R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) ^ 2 * (u0 + ((0 : ℕ) : ℝ) * Δ) = u0 * Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', one_pow, mul_one, mul_comm]
    have hF0 : -(u0 ^ 2 * Real.log (u0 + ((0 : ℕ) : ℝ) * Δ)) = -(u0 ^ 2 * Real.log u0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
    have hl := mul_le_mul_of_nonneg_left (log_abs_sub_neg_le hu0 hΔ R h_loc_3326) (sq_nonneg u0)
    rw [mul_sub] at hl
    refine key.trans ?_
    rw [h0, hF0]
    linarith

theorem prime_matrix_vanishing {u0 Δ T : ℝ} (hu0 : 0 < u0) (hΔ : 0 < Δ) (hT : 0 ≤ T) {R : ℕ}
    (hRT : ((R : ℝ) - 1) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ≤ Δ + integral_cutoff u0 T := by
  unfold integral_cutoff
  have exh_100 : 0 ≤ Real.log (1 + T / u0) := Real.log_nonneg (by
    have : 0 ≤ T / u0 := by positivity
    linarith)
  cases R with
  | zero => simp; positivity
  | succ R =>
    have h_loc_3326 : (R : ℝ) * Δ ≤ T := by push_cast at hRT; linarith
    have exists_square_parameter_configuration : ∀ r : ℕ, Δ * (u0 / (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) ≤
        -(u0 * Real.log (u0 + (r : ℝ) * Δ)) -
          -(u0 * Real.log (u0 + ((r + 1 : ℕ) : ℝ) * Δ)) := by
      intro r
      have hx : 0 < u0 + (r : ℝ) * Δ := by positivity
      have hy : u0 + ((r + 1 : ℕ) : ℝ) * Δ = (u0 + (r : ℝ) * Δ) + Δ := by push_cast; ring
      rw [hy]
      have e : Δ * (u0 / (u0 + (r : ℝ) * Δ + Δ)) = u0 * (Δ / (u0 + (r : ℝ) * Δ + Δ)) := by
        rw [mul_div_assoc', mul_div_assoc', mul_comm]
      rw [e]
      have h := mul_le_mul_of_nonneg_left (div_le_log_sub_log hx hΔ.le) hu0.le
      linarith
    have key := sum_le_telescoping
      (g := fun r : ℕ => Δ * (u0 / (u0 + r * Δ)))
      (F := fun r : ℕ => -(u0 * Real.log (u0 + r * Δ))) exists_square_parameter_configuration R
    beta_reduce at key
    have h0 : Δ * (u0 / (u0 + ((0 : ℕ) : ℝ) * Δ)) = Δ := by
      rw [Nat.cast_zero, zero_mul, add_zero, div_self hu0.ne', mul_one]
    have hF0 : -(u0 * Real.log (u0 + ((0 : ℕ) : ℝ) * Δ)) = -(u0 * Real.log u0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
    have hl := mul_le_mul_of_nonneg_left (log_abs_sub_neg_le hu0 hΔ R h_loc_3326) hu0.le
    rw [mul_sub] at hl
    refine key.trans ?_
    rw [h0, hF0]
    linarith

theorem residue_polynomial_estimate {Δ : ℝ} (hΔ : 0 < Δ) (R : ℕ) :
    ∑ r ∈ Finset.range R, Δ * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Δ + 2 := by
  cases R with
  | zero => simp; linarith
  | succ R =>
    have exists_square_parameter_configuration : ∀ r : ℕ, Δ * Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) ≤
        2 * Real.exp (-((r : ℝ) * Δ / 2)) - 2 * Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) := by
      intro r
      have hE := Real.exp_pos (-(((r + 1 : ℕ) : ℝ) * Δ / 2))
      have e : Real.exp (-((r : ℝ) * Δ / 2)) =
          Real.exp (-(((r + 1 : ℕ) : ℝ) * Δ / 2)) * Real.exp (Δ / 2) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e]
      have h := Real.add_one_le_exp (Δ / 2)
      nlinarith [mul_nonneg hE.le (by linarith : (0 : ℝ) ≤ Real.exp (Δ / 2) - (Δ / 2 + 1))]
    have key := sum_le_telescoping
      (g := fun r : ℕ => Δ * Real.exp (-((r : ℝ) * Δ / 2)))
      (F := fun r : ℕ => 2 * Real.exp (-((r : ℝ) * Δ / 2))) exists_square_parameter_configuration R
    beta_reduce at key
    have h0 : Δ * Real.exp (-(((0 : ℕ) : ℝ) * Δ / 2)) = Δ := by simp
    have hF0 : 2 * Real.exp (-(((0 : ℕ) : ℝ) * Δ / 2)) = 2 := by simp
    have hne_107 : 0 ≤ 2 * Real.exp (-((R : ℝ) * Δ / 2)) := by positivity
    linarith

end ExtendedRiemannHypothesis_1.IntegrableSums
