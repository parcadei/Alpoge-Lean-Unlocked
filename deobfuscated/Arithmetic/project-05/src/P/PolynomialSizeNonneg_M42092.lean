import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_zero : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def bivariate_polynomial_height_1 (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem polynomial_size_nonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ bivariate_polynomial_height_1 P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem height_eq_sum_house (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : bivariate_polynomial_height_1 P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_coe_zero

private theorem house_coeff_le_height_1 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ bivariate_polynomial_height_1 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_coe_zero]
    exact polynomial_size_nonneg P

private theorem bivariate_polynomial_height_add_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (P + Q) ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 Q := by
  classical
  rw [height_eq_sum_house (P + Q) (support_add (p := P) (q := Q)),
    height_eq_sum_house P Finset.subset_union_left, height_eq_sum_house Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem bivariate_height_sum_le_1 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, bivariate_polynomial_height_1 (P i) :=
  Finset.le_sum_of_subadditive bivariate_polynomial_height_1 (by simp [bivariate_polynomial_height_1]) bivariate_polynomial_height_add_le s P

private theorem bivariate_height_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    bivariate_polynomial_height_1 (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [height_eq_sum_house _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem polynomial_height_mul_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    bivariate_polynomial_height_1 (P * Q) ≤ bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold bivariate_polynomial_height_1
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (bivariate_height_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem polynomial_bound_one_le_one : bivariate_polynomial_height_1 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_height_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem polynomial_norm_pow_le (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    bivariate_polynomial_height_1 (P ^ n) ≤ bivariate_polynomial_height_1 P ^ n := by
  induction n with
  | zero => simpa using polynomial_bound_one_le_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_height_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (polynomial_size_nonneg P))

private theorem house_int_cast_eq_abs (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem height_second_variable_le_one : bivariate_polynomial_height_1 (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (bivariate_height_monomial_le _ 1).trans ?_
  have := house_int_cast_eq_abs (F := F) 1
  push_cast at this
  simp [this]

private theorem height_linear_form_le_succ (j : ℕ) :
    bivariate_polynomial_height_1 (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1) ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (bivariate_polynomial_height_add_le _ _).trans ?_
  refine (add_le_add (bivariate_height_monomial_le _ _) (bivariate_height_monomial_le _ _)).trans ?_
  rw [house_int_cast_eq_abs, house_int_cast_eq_abs]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem bivariate_polynomial_expansion (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    finite_polynomial_system_estimate j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [finite_polynomial_system_estimate, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem support_exponents_add_eq_degree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem card_support_le_of_homogeneous {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_) (fun d hd e he hde => ?_)
        · have := support_exponents_add_eq_degree hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := support_exponents_add_eq_degree hG hd
          have h2 := support_exponents_add_eq_degree hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_le_exp_of_height_bound (c : 𝓞 F) {B : ℝ} (h : lie_hom_of_commutator c ≤ B) : house ((c : 𝓞 F) : F) ≤ Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (lie_hom_of_commutator c) := by
    unfold lie_hom_of_commutator
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (lie_hom_of_commutator c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem house_eval_le_of_coeff_bound {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) :
    bivariate_polynomial_height_1 (finite_polynomial_system_estimate (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [bivariate_polynomial_expansion]
  refine (bivariate_height_sum_le_1 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_loc_5629 : ∀ d ∈ G.support, bivariate_polynomial_height_1 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := support_exponents_add_eq_degree hG hd; omega
    calc _ ≤ bivariate_polynomial_height_1 (C (G.coeff d)) * bivariate_polynomial_height_1 ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          polynomial_height_mul_le _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (polynomial_size_nonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (bivariate_height_monomial_le 0 _).trans (house_le_exp_of_height_bound _ (hc d))
          · refine (polynomial_height_mul_le _ _).trans (mul_le_mul ?_ ?_ (polynomial_size_nonneg _) (by positivity))
            · exact (polynomial_norm_pow_le _ _).trans (pow_le_pow_left₀ (polynomial_size_nonneg _) (height_linear_form_le_succ j) _)
            · exact (polynomial_norm_pow_le _ _).trans (pow_le_one₀ (polynomial_size_nonneg _) height_second_variable_le_one)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, bivariate_polynomial_height_1 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum h_loc_5629
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_of_homogeneous hG) (by positivity)

theorem indexed_witt_vector_1 : specialized_integral_coeff_bound := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have pol_110 : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) (one_le_pow₀ hj))
  have h_loc_2879 : house ((((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_height_1 _ _).trans (house_eval_le_of_coeff_bound j hG hc)
  have exh_100 : lie_hom_of_commutator ((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i) ≤ Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold lie_hom_of_commutator
    exact Real.log_le_log (by positivity) (max_le pol_110 h_loc_2879)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end w_arith.ridout_form_condition
