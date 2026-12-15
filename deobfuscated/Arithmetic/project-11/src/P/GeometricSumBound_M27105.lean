import P.HeightZero_M20233
import P.PolynomialSizeNonneg_M94190

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial w_arith.D

def auxiliary_degree_bound_2 (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section h_arg_6051

variable {F : Type} [Field F] [NumberField F]

private theorem height_matrix_pow_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, bivariate_polynomial_height (M i j) ≤ B) (k : ℕ) (i j : n) :
    bivariate_polynomial_height ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact bivariate_height_one_le
    · simp [bivariate_height_zero_1]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc bivariate_polynomial_height (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (bivariate_height_sum_le _ _).trans <| Finset.sum_le_sum fun l _ =>
            (bivariate_height_mul_le _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (bivariate_polynomial_height_nonneg _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem height_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, bivariate_polynomial_height (M i j) ≤ B) :
    bivariate_polynomial_height M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc bivariate_polynomial_height (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (bivariate_height_sum_le _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (height_smul_le _ _).trans <| (height_prod_le _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => bivariate_polynomial_height_nonneg _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem height_mod_monic_coeff_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    bivariate_polynomial_height ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), bivariate_polynomial_height (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), bivariate_polynomial_height (G.coeff l) :=
    Finset.sum_nonneg fun l _ => bivariate_polynomial_height_nonneg _
  have h_loc_3096 : bivariate_polynomial_height ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact bivariate_height_one_le
    · simp [bivariate_height_zero_1]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have h_loc_4101 : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have exists_weighted_homogeneous_monic_relation : (X ^ k - G).degree < G.degree := h_loc_4101 ▸
      degree_sub_lt_left h_loc_4101 (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, exists_weighted_homogeneous_monic_relation⟩).2, coeff_sub, sub_eq_add_neg]
    refine (bivariate_height_add_le _ _).trans ?_
    rw [bivariate_height_neg]
    have := Finset.single_le_sum (f := fun l => bivariate_polynomial_height (G.coeff l))
      (fun l _ => bivariate_polynomial_height_nonneg _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem height_left_mul_matrix_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    bivariate_polynomial_height
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), bivariate_polynomial_height (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have h_loc_10914 : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [h_loc_10914]
  exact height_mod_monic_coeff_le G hG hj i.isLt

end h_arg_6051

private theorem geometric_sum_bound (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have tangent_size_one_of_height_axioms : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ tangent_size_one_of_height_axioms (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem log_max_le_auxiliary_degree {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ auxiliary_degree_bound_2 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h_loc_22225
  set e : ℕ := N * (N + 1) with h_arg_11472
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_ne_zero_368 : (0 : ℝ) < Q := by rw [h_loc_22225]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have exh_100 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (exh_100 N) (Nat.cast_nonneg N)
  have h_mem_608 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := exh_100 N
    have h4 := exh_100 (N + 1)
    have h5 := exh_100 (a * N)
    rw [h_loc_22225]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_loc_2751 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h_mem_608 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_7821 : (e : ℝ) = N * (N + 1) := by rw [h_arg_11472]; push_cast; ring
  have h_loc_16502 : (auxiliary_degree_bound_2 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_loc_7821]
    unfold auxiliary_degree_bound_2
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_mem_1801 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have abv_100 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_loc_16502]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_mem_1801) hL]

theorem number_field_monic_polynomial_bound :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      WeightedHomogeneousMonic a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((bivariate_eliminant G H).coeff m : 𝓞 F) : F))) ≤ auxiliary_degree_bound_2 a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN h_loc_10253 h_loc_23519 hHL m
  have h_le_4422 : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with h_arg_4937
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have hco_100 k : bivariate_polynomial_height (G.coeff k) ≤ s :=
    bivariate_height_le_of_log_bound _ (coeff_total_degree_le_1 hG k) (h_loc_23519 k)
  have h_loc_1738 k : bivariate_polynomial_height (H.coeff k) ≤ s := bivariate_height_le_of_log_bound _ (h_loc_10253 k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), bivariate_polynomial_height (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => bivariate_polynomial_height_nonneg _)
  have h_loc_22652 : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => hco_100 k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_le_4422]
  have hM i j : bivariate_polynomial_height (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [h_le_4422] using height_left_mul_matrix_le G hG.monic i j
  have hP i j : bivariate_polynomial_height (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (bivariate_height_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (bivariate_height_mul_le _ _).trans
      (mul_le_mul (h_loc_1738 k) ?_ (bivariate_polynomial_height_nonneg _) (by positivity))
    simpa only [hcard] using height_matrix_pow_le _ hB0 hM k i j
  have dif_105 : bivariate_polynomial_height (bivariate_eliminant G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, bivariate_eliminant, ← Algebra.norm_eq_matrix_det] using
      height_det_le _ hP
  refine log_max_le_auxiliary_degree a N d hL ?_
  calc house (((bivariate_eliminant G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (house_coeff_le_height _ m).trans dif_105
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (geometric_sum_bound N hs hB0 h_loc_22652) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [h_arg_4937]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ExplicitBounds_1.Curves_1
