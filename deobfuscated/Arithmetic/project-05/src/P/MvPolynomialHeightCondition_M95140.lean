module
public import P.FractionalLinearDifference_M62941
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial Height AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

variable {F : Type} [Field F] [NumberField F]

private lemma binary_monomial_coeff_height_nonpos (n k : ℕ) (m : Fin 2 →₀ ℕ) :
    ht ((MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (n - k) : MvPolynomial (Fin 2) F).coeff m) ≤
      0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma log_height_powers_le (hF : number_field_uniformity_hypothesis) (n : ℕ) (w : F) :
    logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) ≤
      finrank ℚ F * ((n : ℝ) + 1) ^ 2 + n * logHeight₁ w := by
  let p : Fin (n + 1) → MvPolynomial (Fin 2) F :=
    fun k ↦ MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (n - k)
  have hom (k : Fin (n + 1)) : (p k).IsHomogeneous n := by
    have h := ((MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow (k : ℕ)).mul
      ((MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow (n - k))
    rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.isLt)] at h
  have hC := hF F (Fin (n + 1)) p n 0 le_rfl (fun k ↦ (hom k).totalDegree_le)
    (fun k m ↦ binary_monomial_coeff_height_nonpos n k m)
  have h := logHeight_eval_le hom ![w, 1]
  simp only [mul_zero, add_zero, mul_one] at hC
  rw [logHeight₁_eq_logHeight]
  simp only [p, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one] at h
  linarith

private lemma log_height_polynomial_pair_eval_le (hT : log_abs_le_height_of_primitive_tuple) (A B : F[X]) {n g : ℕ}
    (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ n) (h_loc_20630 : ∀ k, ht (A.coeff k) ≤ g)
    (hBg : ∀ k, ht (B.coeff k) ≤ g) (z w : F) :
    logHeight₁ (polynomial_pair_eval_1 A B z w) ≤
      logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) +
        finrank ℚ F * (Real.log (2 * (n + 1)) + 4 * (n + 1) * g) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  let M : Fin 2 × (Fin 2 × Fin (n + 1)) → F := fun a ↦
    if a.1 = 0 then (if a.2.1 = 0 then A.coeff a.2.2 else B.coeff a.2.2)
    else if a.2 = (1, 0) then 1 else 0
  set v : Fin 2 × Fin (n + 1) → F := fun a ↦ ![z, 1] a.1 * w ^ (a.2 : ℕ)
  have wed_100 : logHeight v = logHeight₁ z + logHeight (fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) := by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_fun_mul_eq (x := ![z, 1]) (y := fun k : Fin (n + 1) ↦ w ^ (k : ℕ)) (by simp)
      (Function.ne_iff.mpr ⟨0, by simp⟩)
  have h_loc_24619 : (fun j ↦ ∑ a, M (j, a) * v a) = ![polynomial_pair_eval_1 A B z w, 1] := by
    funext j
    fin_cases j
    · simp only [polynomial_pair_eval_1, eval_eq_sum_range' (Nat.lt_succ_of_le hA),
        eval_eq_sum_range' (Nat.lt_succ_of_le hB), Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ z * (A.coeff k * w ^ k)),
        ← Fin.sum_univ_eq_sum_range (fun k ↦ B.coeff k * w ^ k)]
      simp [M, v, Fintype.sum_prod_type, mul_left_comm]
    · simp [M, v]
  have hM : logHeight M ≤ finrank ℚ F * (4 * (n + 1) * g) := by
    refine (hT F _ M).trans ?_
    calc ∑ a, logHeight₁ (M a)
        ≤ ∑ _a : Fin 2 × (Fin 2 × Fin (n + 1)), (finrank ℚ F * g : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h : ht (M a) ≤ g := by simp only [M]; split_ifs <;> simp [h_loc_20630, hBg]
          simp only [ht] at h
          rw [div_le_iff₀ hd] at h
          linarith
      _ = finrank ℚ F * (4 * (n + 1) * g) := by simp; ring
  have h := logHeight_linearMap_apply_le M v
  rw [h_loc_24619, wed_100, ← logHeight₁_eq_logHeight, totalWeight_eq_finrank] at h
  have hcard : (Nat.card (Fin 2 × Fin (n + 1)) : ℝ) = 2 * (n + 1) := by simp
  rw [hcard] at h
  linarith

private lemma quadratic_log_expression_le_growth {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ} (hn : n ≤ g) :
    ((n : ℝ) + 1) ^ 2 + Real.log (2 * (n + 1)) + 4 * (n + 1) * g ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (hG.weight_lt_of_boundary_bound g) (by norm_num)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h7 : 7 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  have log_height_nat_cast_le_finrank_mul : 7 * (g + 1) ^ 2 ≤ G' g := hL.le (hG.mat_101 h7 (hG.pow_le_span_bounded_monomials h1 h2)) (by norm_num)
  have h_loc_17422 : (7 * ((g : ℝ) + 1) ^ 2) ≤ G' g := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have exh_100 : Real.log (2 * (n + 1)) ≤ 2 * (n + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hng hg]

theorem mv_polynomial_height_condition : field_ideal_condition_3 := by
  intro G G' hL hT hF g n F _ _ A B hn hA hB h_loc_20630 hBg z w
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_polynomial_pair_eval_le hT A B hA hB h_loc_20630.2 hBg.2 z w
  have hp := log_height_powers_le hF n w
  have hc := mul_le_mul_of_nonneg_left (quadratic_log_expression_le_growth hL hn) hd.le
  simp only [ht]
  rw [div_le_iff₀ hd]
  have he : (logHeight₁ z / finrank ℚ F + n * (logHeight₁ w / finrank ℚ F) + G' g) *
      finrank ℚ F = logHeight₁ z + n * logHeight₁ w + finrank ℚ F * G' g := by
    field_simp
  rw [he]
  nlinarith

end Corollaries_1.NumberFieldPolynomials_4
