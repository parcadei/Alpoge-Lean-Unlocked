import P.WeightedNormMulLe_M80082

noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace The_100

section DifferentialExactness
variable {K : Type} [Field K]

lemma homogeneous_of_homogeneous_mul {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have h_loc_5629 : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have exists_weighted_homogeneous_monic_relation : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← exists_weighted_homogeneous_monic_relation]
  by_contra eva_108
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma homogeneous_bind_linear_2 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma swapped_variables_homogeneous : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma homogeneous_coordinate_transform_1 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma aeval_swap_variables (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma aeval_bind_coordinate_substitution (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end DifferentialExactness

end The_100

open The_100 in
theorem polynomial_elimination_condition_holds_7 : substitution_of_integral_polynomial_tests := by
  intro hSC h_loc_9366 p _ hp
  obtain ⟨h_exists_185, h_loc_23921⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, dif_105⟩ := h_loc_9366 p hp
  choose Q hQ using fun i => (hBA i).2
  have h_loc_15541 : (X 0 + X 1 : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (padic_matrix_set_transform p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have h_loc_6632 : (Q i).IsHomogeneous δ := by
      refine homogeneous_of_homogeneous_mul hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := padic_matrix_set_transform p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul h_exists_185
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (homogeneous_bind_linear_2 hB swapped_variables_homogeneous).neg, homogeneous_bind_linear_2 hA swapped_variables_homogeneous, h1, h2⟩
    · exact ⟨δ, (homogeneous_bind_linear_2 hB homogeneous_coordinate_transform_1).neg, homogeneous_bind_linear_2 h_loc_6632 homogeneous_coordinate_transform_1, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change hypersurface_of_finite_trdeg (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = hypersurface_of_finite_trdeg (B i) (A i) a b
      simp only [hypersurface_of_finite_trdeg, linear_independence_of_constants_field, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_swap_variables]
      ring
    · change hypersurface_of_finite_trdeg (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        hypersurface_of_finite_trdeg (B i) (A i) a b
      have log_height_add_le_of_finrank_le := ((h_loc_23921 S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) h_loc_15541
        simpa using h
      have h_loc_18077 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at h_loc_18077
      simp only [hypersurface_of_finite_trdeg, linear_independence_of_constants_field, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_bind_coordinate_substitution,
        WittVector.add_coeff_zero, add_sub_cancel_left, log_height_add_le_of_finrank_le]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * h_loc_18077
  · intro a b hu
    by_contra eva_108
    push_neg at eva_108
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p))).ne_zero
    have analytic_polynomial_condition_of_special_linear : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p))).ne_zero
    have h_loc_2765 : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := eva_108 0
    have e1 := eva_108 1
    simp only [hypersurface_of_finite_trdeg, Matrix.cons_val_zero] at e0 e1
    have h_loc_17015 := congrArg (aeval ![a.coeff 0, b.coeff 0]) dif_105
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at h_loc_17015
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * h_loc_17015
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ analytic_polynomial_condition_of_special_linear)) hc) (pow_ne_zero _ h_loc_2765) hz

end w_arith.Flat.LieFactorIsomorphism
