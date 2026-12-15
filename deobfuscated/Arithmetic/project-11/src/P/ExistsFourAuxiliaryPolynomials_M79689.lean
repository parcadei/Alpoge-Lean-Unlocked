import P.PresentationBound_M80614
import P.ExistsHomogeneousPair_M42316

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (exists_homogeneous_pair_1)

section Shift

variable {K : Type} [Field K]

private def weierstrass_word_polynomial_1 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma bivariate_lift_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    weierstrass_word_polynomial_1 h ≠ 0 := by
  have local_valuation_transfer_of_variable_family : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← local_valuation_transfer_of_variable_family, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma homogeneous_binary_transform {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (weierstrass_word_polynomial_1 h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [weierstrass_word_polynomial_1] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma bivariate_lift_substitution (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((w_arith.translated_modular_norm.IntegralLieBracketBasis.a : w_arith.translated_modular_norm.IntegralLieBracketBasis r), i), (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)] (weierstrass_word_polynomial_1 h) =
        indexed_bivariate_lift K d r h i := by
  have : (rename ![((w_arith.translated_modular_norm.IntegralLieBracketBasis.a : w_arith.translated_modular_norm.IntegralLieBracketBasis r), i), (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i), X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) - X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def presentation_coordinate_polynomial (i : Fin d) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
  X (w_arith.translated_modular_norm.IntegralLieBracketBasis.t, i) * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i) + X (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) * (X
      (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) - X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i))

private lemma presentation_coordinate_identity (i : Fin d) :
    (presentation_coordinate_polynomial (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma exists_homogeneous_pair_2 (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * presentation_coordinate_polynomial i ^ G =
        indexed_bivariate_lift K d r h i * Q₁ + X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = weierstrass_word_polynomial_1 h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using exists_homogeneous_pair_1 (bivariate_lift_ne_zero h0) (homogeneous_binary_transform hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((w_arith.translated_modular_norm.IntegralLieBracketBasis.a : w_arith.translated_modular_norm.IntegralLieBracketBasis r), i), (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
    X (w_arith.translated_modular_norm.IntegralLieBracketBasis.t, i) ^ (k : ℕ) * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (w_arith.translated_modular_norm.IntegralLieBracketBasis.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, presentation_coordinate_polynomial, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have prime_bound_of_valuation_reduction := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, bivariate_lift_substitution, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at prime_bound_of_valuation_reduction
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (w_arith.translated_modular_norm.IntegralLieBracketBasis.t, i) ^ (k : ℕ) * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * prime_bound_of_valuation_reduction

private lemma presentation_fourth_eq_sum (i : Fin d) :
    presentation_coordinates K d r 4 i = X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) - (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i) + X
        (w_arith.translated_modular_norm.IntegralLieBracketBasis.b, i)) := by
  simp [presentation_coordinates, w_arith.translated_modular_norm.rel]

private lemma presentation_fifth_eq_product (i : Fin d) :
    presentation_coordinates K d r 5 i =
      X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) - (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.b, i) + X
          (w_arith.translated_modular_norm.IntegralLieBracketBasis.t, i) * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.a, i)) := by
  simp [presentation_coordinates, w_arith.translated_modular_norm.rel]

theorem exists_four_auxiliary_polynomials (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) ^ G =
        indexed_bivariate_lift K d r h i * Q₁ + X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ G * Q₂ + presentation_coordinates K d r 4 i * Q₃
            +
          presentation_coordinates K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_homogeneous_pair_2 (r := r) h δ G i h0 hh
  let D : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) ^ j *
        presentation_coordinate_polynomial i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) ^ j * presentation_coordinate_polynomial (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((presentation_coordinate_identity i).pow _))
  have h_le_7129 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (w_arith.translated_modular_norm.IntegralLieBracketBasis.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    h_le_7129.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.m, i) : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d)
      K) (presentation_coordinate_polynomial i) G
    rw [presentation_fourth_eq_sum, presentation_fifth_eq_product]
    simp only [D, ← Finset.mul_sum]
    unfold presentation_coordinate_polynomial at hsum hg ⊢
    linear_combination hsum - X (w_arith.translated_modular_norm.IntegralLieBracketBasis.c, i) ^ δ * hg

end ExplicitBounds_1.PolynomialDegree_4
