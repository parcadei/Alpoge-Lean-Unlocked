import P.CoeffOneMul_M10991
import P.WittPolynomialWitness_M39600

noncomputable section
namespace ExplicitBounds_1.Curves_1
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem eval_constant_degree_atlas (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    constant_degree_atlas K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![constant_degree_atlas K g, constant_degree_atlas K h] c :=
  hom_commutes_with_binary_evaluation (constant_degree_atlas K).toRingHom c g h

private def ternary_witt_polynomial_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map witt_constant_coeff f).IsWeightedHomogeneous (ternary_exponent a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (ternary_exponent a) (p * e) ∧
    (eval₂ (WittVector.map C) (witt_coordinate_triple p K) f).coeff 0 =
      constant_degree_atlas K (map witt_constant_coeff f) ∧
    (eval₂ (WittVector.map C) (witt_coordinate_triple p K) f).coeff 1 =
      ∑ j, constant_degree_atlas K (pderiv j (map witt_constant_coeff f) ^ p) * X (j, 1) + constant_degree_atlas K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map witt_constant_coeff f) ^ p * X j ^ (p - 1) -
      map witt_constant_coeff f ^ (p - 1) * pderiv j (map witt_constant_coeff f)

private theorem weighted_condition_zero_1 (e : ℕ) : ternary_witt_polynomial_condition p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem witt_constant_weight_zero (c : WittVector p K) : ternary_witt_polynomial_condition p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [constant_degree_atlas, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, constant_degree_atlas, rename_C]
  rfl

private theorem ternary_variable_condition (i : Fin 3) : ternary_witt_polynomial_condition p K a (ternary_exponent a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [witt_coordinate_triple, constant_degree_atlas], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [witt_coordinate_triple, constant_degree_atlas, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem ternary_witt_polynomial_condition.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : ternary_witt_polynomial_condition p K a e g) (hh : ternary_witt_polynomial_condition p K a e h) :
    ternary_witt_polynomial_condition p K a e (g + h) := by
  obtain ⟨hg0, C1, integral_finset, hg1, hg2, hg3⟩ := hg
  obtain ⟨log_height_linear_family, card_common_zeros_le_of_not_dvd, finite_group_eq, h_le_3732, h_loc_110, h_loc_8368⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add log_height_linear_family,
    C1 + card_common_zeros_le_of_not_dvd + eval₂Hom (Int.castRingHom _) ![map witt_constant_coeff g, map witt_constant_coeff h]
      (bivariate_integer_polynomial p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (integral_finset.add finite_group_eq).add
      (eval_weighted_homogeneous (bivariate_polynomial_homogeneous p) hg0 log_height_linear_family)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_le_3732, map_add, map_add]
  · rw [eval₂_add, witt_constant_coeff_eval, hg1, h_le_3732, hg2, h_loc_110, map_add (map witt_constant_coeff),
      ← eval_constant_degree_atlas]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map witt_constant_coeff), map_add, map_add, hg3, h_loc_8368, pderiv_eval_bivariate,
      pderiv_bivariate_left, pderiv_bivariate_right]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem ternary_witt_polynomial_condition.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : ternary_witt_polynomial_condition p K a e₁ g) (hh : ternary_witt_polynomial_condition p K a e₂ h) :
    ternary_witt_polynomial_condition p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, integral_finset, hg1, hg2, hg3⟩ := hg
  obtain ⟨log_height_linear_family, card_common_zeros_le_of_not_dvd, finite_group_eq, h_le_3732, h_loc_110, h_loc_8368⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul log_height_linear_family,
    map witt_constant_coeff g ^ p * card_common_zeros_le_of_not_dvd + map witt_constant_coeff h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have shifted_commutator_sandwich_eq_zero := (hg0.pow p).mul finite_group_eq
    have mul_106 := (log_height_linear_family.pow p).mul integral_finset
    rw [smul_eq_mul, ← mul_add] at shifted_commutator_sandwich_eq_zero
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at mul_106
    exact shifted_commutator_sandwich_eq_zero.add mul_106
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_le_3732, map_mul, map_mul]
  · rw [eval₂_mul, coeff_one_mul_1, hg1, h_le_3732, hg2, h_loc_110]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have ten_101 (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map witt_constant_coeff)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_loc_8368, mul_zero, add_zero,
      add_pow_char]
    simp only [ten_101]
    ring

private theorem ternary_witt_polynomial_condition.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : ternary_witt_polynomial_condition p K a e g) (n : ℕ) : ternary_witt_polynomial_condition p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_constant_weight_zero (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem weighted_condition_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    ternary_witt_polynomial_condition p K a (Finsupp.weight (ternary_exponent a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (ternary_exponent a) m =
      0 + (m 0 * ternary_exponent a 0 + m 1 * ternary_exponent a 1 + m 2 * ternary_exponent a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (witt_constant_weight_zero c).mul ((((ternary_variable_condition 0).pow _).mul ((ternary_variable_condition 1).pow _)).mul
    ((ternary_variable_condition 2).pow _))

theorem exists_weighted_homogeneous_lift_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (ternary_exponent a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (ternary_exponent a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K) f).coeff 0 =
        constant_degree_atlas K (MvPolynomial.map witt_constant_coeff f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K) f).coeff 1 =
        ∑ j, constant_degree_atlas K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff f) ^ p) *
          MvPolynomial.X (j, 1) + constant_degree_atlas K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map witt_constant_coeff f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff f) := by
  have key : ternary_witt_polynomial_condition p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => ternary_witt_polynomial_condition.add) (weighted_condition_zero_1 e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using weighted_condition_monomial (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end ExplicitBounds_1.Curves_1
