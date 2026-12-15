import P.CoeffOneMul_M73302

noncomputable section
namespace w_arith.IntegralPoints_1.FinitePrefixPermutation
open MvPolynomial
open w_arith.D (witt_constant_coeff_1 triple_sub_one_mul_eq_zero block_matrix_eval)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def weighted_witt_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map witt_constant_coeff_1 f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) f).coeff 0 = block_matrix_eval K (MvPolynomial.map witt_constant_coeff_1 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) f).coeff 1 =
      ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f) ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map witt_constant_coeff_1 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 f)

omit [CharP K p] in
theorem weighted_witt_zero (e : ℕ) : weighted_witt_condition p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem weighted_witt_constant (c : WittVector p K) : weighted_witt_condition p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, block_matrix_eval, rename_C]
    rfl
  · simp [block_matrix_eval, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem weighted_witt_variable (i : Fin 3) : weighted_witt_condition p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [triple_sub_one_mul_eq_zero, block_matrix_eval]
  · fin_cases i <;> simp [triple_sub_one_mul_eq_zero, block_matrix_eval, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem weighted_witt_condition.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : weighted_witt_condition p K ω e g)
    (hh : weighted_witt_condition p K ω e h) : weighted_witt_condition p K ω e (g + h) := by
  obtain ⟨hg0, C1, integral_finset, hg1, hg2, hg3⟩ := hg
  obtain ⟨log_height_linear_family, card_common_zeros_le_of_not_dvd, finite_group_eq, h_le_3732, h_loc_110, h_loc_8368⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add log_height_linear_family,
    C1 + card_common_zeros_le_of_not_dvd + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map witt_constant_coeff_1 g, MvPolynomial.map witt_constant_coeff_1 h]
      (D.bivariate_integer_polynomial p), ?_, ?_, ?_, ?_⟩
  · exact (integral_finset.add finite_group_eq).add (D.eval_weighted_homogeneous (D.bivariate_polynomial_homogeneous p) hg0 log_height_linear_family)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_le_3732, map_add, map_add]
  · rw [eval₂_add, D.witt_constant_coeff_eval, hg1, h_le_3732, hg2, h_loc_110, map_add (MvPolynomial.map witt_constant_coeff_1), ← D.eval_block_matrix_pair]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map witt_constant_coeff_1), map_add, map_add, hg3, h_loc_8368, D.pderiv_eval_bivariate,
      D.pderiv_bivariate_left, D.pderiv_bivariate_right]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem weighted_witt_condition.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : weighted_witt_condition p K ω e₁ g)
    (hh : weighted_witt_condition p K ω e₂ h) : weighted_witt_condition p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, integral_finset, hg1, hg2, hg3⟩ := hg
  obtain ⟨log_height_linear_family, card_common_zeros_le_of_not_dvd, finite_group_eq, h_le_3732, h_loc_110, h_loc_8368⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul log_height_linear_family,
    MvPolynomial.map witt_constant_coeff_1 g ^ p * card_common_zeros_le_of_not_dvd + MvPolynomial.map witt_constant_coeff_1 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have shifted_commutator_sandwich_eq_zero := (hg0.pow p).mul finite_group_eq
    have mul_106 := (log_height_linear_family.pow p).mul integral_finset
    have tez_100 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have twm_100 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [tez_100] at shifted_commutator_sandwich_eq_zero
    rw [twm_100] at mul_106
    exact shifted_commutator_sandwich_eq_zero.add mul_106
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_le_3732, map_mul, map_mul]
  · rw [eval₂_mul, D.coeff_one_mul_1, hg1, h_le_3732, hg2, h_loc_110]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map witt_constant_coeff_1)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_loc_8368, mul_zero, add_zero]
    rw [add_pow_char]
    have ten_101 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [ten_101]
    ring

theorem weighted_witt_condition.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : weighted_witt_condition p K ω e g) (n : ℕ) :
    weighted_witt_condition p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using weighted_witt_constant (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem weighted_witt_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    weighted_witt_condition p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (weighted_witt_constant c).mul ((((weighted_witt_variable 0).pow _).mul ((weighted_witt_variable 1).pow _)).mul ((weighted_witt_variable 2).pow _))

theorem weighted_witt_condition_of_homogeneous {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : weighted_witt_condition p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (weighted_witt_condition p K ω e) (fun _ _ h1 h2 => h1.add h2) (weighted_witt_zero e) ?_
  intro m hm
  have hm' := weighted_witt_monomial (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end w_arith.IntegralPoints_1.FinitePrefixPermutation
