import P.LaurentMonomialAdd_M42016
import P.FinitePlaceIntCastLeOne_M07896
import P.IdealLogarithmBound_M12819
import P.PeriodMatrixBoundPrincipleHolds_M52950

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

private theorem number_field_height_zero_le {K : Type} [Field K] [NumberField K] : number_field_height (0 : K) ≤ 0 := by
  have := (num_103 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem height_one_nonpos {K : Type} [Field K] [NumberField K] : number_field_height (1 : K) ≤ 0 := by
  have := (num_103 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem height_int_mul_le {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : number_field_height ((z : K) * y) ≤ D₀ + number_field_height y := by
  have h0 := ((ideal_logarithm_bound period_matrix_bound_principle_holds) K (z : K) y).1
  have h1 := (num_103 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem height_linear_correction_le {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, number_field_height (P.coeff l) ≤ F) (hQ : ∀ i l, number_field_height ((Q i).coeff l) ≤ F)
    (ha : ∀ i, number_field_height (a i) ≤ A) (l : ℕ) :
    number_field_height ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (ideal_logarithm_bound period_matrix_bound_principle_holds) K y z
  have h_le_503 : ∀ i, number_field_height ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact number_field_height_zero_le.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have h_loc_5629 : ∀ i, number_field_height (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_le_503 i))
  have hsum := (num_103 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, number_field_height (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_loc_5629 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have exh_100 := log_two_le_one
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one
  have h4 := hP l
  nlinarith

private theorem recursion_height_bound {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, number_field_height (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      number_field_height ((bounded_exponent_recursion D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [bounded_exponent_recursion] using number_field_height_zero_le
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have exists_square_parameter_configuration : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [bounded_exponent_recursion]
    split_ifs with combine_arithmetic_bounds hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact height_one_nonpos.trans hB
        · exact number_field_height_zero_le.trans hB
      · rw [coeff_zero]
        exact number_field_height_zero_le.trans hB
    · refine (height_linear_correction_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans exists_square_parameter_configuration
      have := height_int_mul_le (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (height_linear_correction_le _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans exists_square_parameter_configuration
      have := height_int_mul_le (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact number_field_height_zero_le.trans hB

theorem height_exponent_matrix_coeff_le {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, number_field_height (c i) ≤ h) (a b : Fin s → Fin (2 * positivity_threshold s D₀)) (l : ℕ) :
    number_field_height ((exponent_polynomial_matrix D₀ c e a b).coeff l) ≤ skolem_positivity_bound s m D₀ h := by
  have hR := recursion_height_bound (positivity_threshold s D₀) D₀ h c e he hc (positivity_cutoff s D₀)
  simp only [exponent_polynomial_matrix, finsetSum_coeff, coeff_C_mul]
  have h_loc_5629 : ∀ i, number_field_height (c i * (bounded_exponent_recursion (positivity_threshold s D₀) c e (positivity_cutoff s D₀)
      (exponent_of_fin (positivity_threshold s D₀) a + e i) b).coeff l) ≤
      h + positivity_cutoff s D₀ * ((m : ℝ) + 1) ^ positivity_cutoff s D₀ * (h + D₀ + 1) :=
    fun i => ((ideal_logarithm_bound period_matrix_bound_principle_holds) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (num_103 K).1 (Fin m) Finset.univ (fun i => c i *
    (bounded_exponent_recursion (positivity_threshold s D₀) c e (positivity_cutoff s D₀)
      (exponent_of_fin (positivity_threshold s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_loc_5629 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ positivity_cutoff s D₀ := by positivity
  have combine_arithmetic_bounds : (h : ℝ) + positivity_cutoff s D₀ * ((m : ℝ) + 1) ^ positivity_cutoff s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ positivity_cutoff s D₀ * (positivity_cutoff s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left combine_arithmetic_bounds (Nat.cast_nonneg (α := ℝ) m)
  unfold skolem_positivity_bound
  push_cast
  nlinarith

end w_arith.Roth_1.Positivity_1
