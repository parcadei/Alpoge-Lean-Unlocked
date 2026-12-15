import P.ExistsGluedResidueData_M36312
import P.PolynomialBoundNonneg_M25511

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial Finset NumberFieldPolynomial_8

section local_function_bound_1

private lemma pivot_coordinate_eq_variable {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    pivot_coordinate_polynomial i₁ a h i₁ = X i₁ := by
  simp [pivot_coordinate_polynomial, ha, hh]

private lemma constant_coeff_taylor_substitution {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (taylor_hom_subst s P) = aeval s P := by
  unfold taylor_hom_subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma prod_vars_pow_eq_monomial {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma constant_add_variable_pow_expansion {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma split_exponent_at_pivot {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma translated_monomial_coeff_triangular {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (eva_108 : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ ArithmeticProductHypotheses i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := split_exponent_at_pivot i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with h_arg_12842
  set a := μ i₁ with h_loc_17518
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [prod_vars_pow_eq_monomial, ← h_arg_12842, constant_add_variable_pow_expansion, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have complex_function_pairing : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with h_loc_1002
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le h_loc_1002]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [eva_108]
        have spe_100 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have finite_prime_condition_of_max_valuation_diff : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, spe_100, finite_prime_condition_of_max_valuation_diff]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end local_function_bound_1

section Bounds

private lemma mem_degree_window_iff_1 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ witt_root_ceiling_bounds r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [witt_root_ceiling_bounds, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma arithmetic_product_irrefl {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ ArithmeticProductHypotheses i₁ i₂ μ μ := by
  unfold ArithmeticProductHypotheses exponent_pair_condition_1; omega

private lemma not_exponent_relation_zero_left {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ exponent_pair_condition_1 i₁ i₂ 0 μ := by
  unfold exponent_pair_condition_1; simp

private lemma degree_eq_pivot_exponent {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : ArithmeticProductHypotheses i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold ArithmeticProductHypotheses exponent_pair_condition_1 at h; simp at h; omega

private lemma normalized_log_discriminant_bound {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_16964 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h_loc_16964 (Real.exp_pos _).le
  have harnack_imaginary_part : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have h_le_4947 : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul harnack_imaginary_part h_le_4947 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have h_le_6180 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have szp_100 : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha h_le_6180 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine szp_100.trans (Real.exp_le_exp.2 ?_)
  have par_101 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have h_measurable_7 := mul_le_mul_of_nonneg_left hA par_101
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have spe_100 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have finite_prime_condition_of_max_valuation_diff : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have integral_polynomial_hypothesis_of_aux_conditions : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have eval_zero_combination_eq_sq : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma weighted_height_pivot_bound {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (eva_108 : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : weighted_polynomial_height ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : weighted_polynomial_height ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → weighted_polynomial_height ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    weighted_polynomial_height ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, weighted_polynomial_height ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases norm_inv_two_mul_i_le_one : i = i₂
      · subst norm_inv_two_mul_i_le_one; simpa [hw, hi1] using h2
      · simpa [hw, hi1, norm_inv_two_mul_i_le_one] using h3 i norm_inv_two_mul_i_le_one
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, eva_108]; ring
    · by_cases norm_inv_two_mul_i_le_one : i = i₂
      · subst norm_inv_two_mul_i_le_one; simp [hw, hi1]; ring
      · simp [hw, hi1, norm_inv_two_mul_i_le_one]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => exists_ad_nilpotent_eigenvector_of_row_pairings i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc weighted_polynomial_height ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, weighted_polynomial_height ℓ (Γ i ^ μ i) := weighted_height_prod_le _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => polynomial_bound_nonneg_1 _ _) fun i _ =>
          (polynomial_norm_pow_le_1 _ _ _).trans (pow_le_pow_left₀ (polynomial_bound_nonneg_1 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma weighted_height_glued_bound {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : BoundedIntegralPolynomialData s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (h_le_3501 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    weighted_polynomial_height ℓ (N.exists_glued_residue_data i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have h_loc_14253 : N.exists_glued_residue_data i = y i + aeval y (map ι (N.h i)) := by
    simp only [BoundedIntegralPolynomialData.exists_glued_residue_data, pivot_coordinate_polynomial, pointed_extension_power_series_relation, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with h_loc_21456
  have h_le_6454 : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [h_loc_21456]; linarith
  have hX : ∀ j, weighted_polynomial_height ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := weighted_height_monomial_le (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := house_one_le (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact house_le_of_forall_place_le _ fun w => (N.infinite_place_bounds w).2
    · have := N.truncated_coefficient_le j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 h_le_3501
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have h_loc_23498 : ∀ j, weighted_polynomial_height ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (weighted_height_sub_le _ _ _).trans ?_
    have h1 := (weighted_norm_mul_le_1 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((weighted_height_constant_le_house _ _).trans (ha j)) (hX i₁) (polynomial_bound_nonneg_1 _ _) (by positivity))
    have h2 := hX j
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [h_loc_21456, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    nlinarith [Real.exp_pos ℓ]
  have hh : weighted_polynomial_height ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine weighted_height_substitution_le ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) h_loc_23498 h_le_6454
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.polynomial_degree_condition_85 i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [h_loc_14253]
  refine (weighted_height_add_le _ _ _).trans ?_
  have h_le_4947 : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ h_le_6454 hm
  have := h_loc_23498 i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma constant_coeff_aeval_of_zero_constant {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem arithmetic_polynomial_separation_holds : arithmetic_polynomial_separation := by
  intro hSR h_le_66 F _ _ r m s i₁ i₂ ℓ β A N Φ γ eva_108 hℓ hβ hA hinv h_ne_zero_669 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := pivot_coordinate_polynomial i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with h_analytic_55
  have h_loc_3878 : mutual_substitution_inverse_mod_order m Φ' G' := polynomial_condition_map ι hinv
  have h_loc_3015 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (h_loc_3878.1 i).1
  have hne_106 : ∀ i, constantCoeff (G' i) = 0 := fun i => (h_loc_3878.1 i).2
  have h_inj_60 : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (mem_degree_window_iff_1 μ).1 hμ
  have par_101 : 2 ≤ m := by omega
  have h_ne_zero_861 : 0 ≤ A := by nlinarith
  have h_le_3501 : β ≤ A := by nlinarith
  obtain ⟨Γ, h_loc_4793, h_le_296, h_le_5140, h_le_6858⟩ := hSR F r m s i₁ i₂ ℓ β A N eva_108 hℓ hβ hA
  have h_loc_20617 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ exponent_pair_condition_1 i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => h_le_66 F r m i₁ i₂ Φ' G' Γ eva_108 h_loc_3878 h_loc_4793 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → polynomial_congruence m (taylor_hom_subst s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose IntegralFieldRealization h_le_7967 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, pivot_coordinate_eq_variable i₁ N.a N.h N.first.1 N.first.2, map_X]
  have h_loc_20352 : ∀ i, polynomial_congruence m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (h_loc_3878.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, IntegralFieldRealization i ^ μ i with hQ
  set differential_coefficient_eval := aeval Φ' (map ι (taylor_hom_subst s Q)) with h_loc_16318
  have h_loc_24646 : pure → differential_coefficient_eval = 0 := by
    intro h; simp [differential_coefficient_eval, Q, h, taylor_hom_subst]
  have h_loc_12506 : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → differential_coefficient_eval.coeff ν = 1) ∧ (ν ≠ μ → ¬ ArithmeticProductHypotheses i₁ i₂ ν μ → differential_coefficient_eval.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have h_loc_20951 : differential_coefficient_eval = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (IntegralFieldRealization i) ^ μ i := by
      rw [h_loc_16318, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, IntegralFieldRealization i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have h_loc_14350 : polynomial_congruence m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact polynomial_congruence_add (polynomial_congruence_refl m _) (h_loc_20352 i₁)
    have h_mem_2389 : ∀ i ∈ univ.erase i₁, polynomial_congruence m (Ψ (IntegralFieldRealization i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine polynomial_congruence_pow (polynomial_congruence_trans ?_ (h_loc_20352 i)) _
      exact polynomial_congruence_aeval_1 h_loc_3015 (polynomial_congruence_map ι (h_le_7967 i hi'))
    have blo_104 : polynomial_congruence m differential_coefficient_eval ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [h_loc_20951]; exact polynomial_congruence_mul (polynomial_congruence_pow h_loc_14350 _) (polynomial_congruence_prod _ h_mem_2389)
    obtain ⟨h1, h2⟩ := translated_monomial_coeff_triangular i₁ i₂ eva_108 (ι (s i₁)) μ ν
    exact ⟨fun e => (blo_104 ν hν).trans (h1 e), fun e hE => (blo_104 ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set bounded_projection_weight := aeval Φ' W with h_loc_17032
  have h_loc_23030 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ exponent_pair_condition_1 i₁ i₂ ν μ →
      bounded_projection_weight.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [h_loc_17032, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, h_loc_20617 ν hν hD]
    split_ifs <;> simp
  choose projective_line_zero_count hzr using fun ν : Fin r →₀ ℕ =>
    exists_integer_house_approx γ h_ne_zero_669 (bounded_projection_weight.coeff ν - (M : F) * differential_coefficient_eval.coeff ν)
  set S := (witt_root_ceiling_bounds r m).filter fun ν => ArithmeticProductHypotheses i₁ i₂ ν μ with hS
  have h_le_6242 : μ ∉ S := fun h => arithmetic_product_irrefl i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (projective_line_zero_count ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have h_mem_158 : ∀ ν ∈ S, z.coeff ν = projective_line_zero_count ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => h_le_6242 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have h_loc_17259 : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, h_le_6242]
  have h_ne_208 : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (taylor_hom_subst s P) with hT
  have h_loc_2670 : T = C (M : F) * map ι (taylor_hom_subst s Q) + map ι (taylor_hom_subst s P') := by
    simp [T, P, taylor_hom_subst]
  have h_loc_18213 : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * differential_coefficient_eval.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : polynomial_congruence m (map ι (taylor_hom_subst s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := polynomial_congruence_map ι hP'
      rwa [map_mul, map_C, pointed_extension_power_series_relation] at this
    have h2 : polynomial_congruence m (aeval Φ' (map ι (taylor_hom_subst s P'))) (C (ι γ) * map ι z) := by
      refine polynomial_congruence_trans (polynomial_congruence_aeval_1 h_loc_3015 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact polynomial_congruence_mul (polynomial_congruence_refl m _) (h_loc_3878.2 _).1
    intro ν hν
    rw [h_loc_2670, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (projective_line_zero_count ν) + (M : F) * differential_coefficient_eval.coeff ν - bounded_projection_weight.coeff ν := ⟨_, rfl⟩
  have h_le_1166 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((bounded_projection_weight.coeff ν - (M : F) * differential_coefficient_eval.coeff ν) - (γ : F) * (projective_line_zero_count ν : F)) := by
      rw [he]; ring
    rw [h, house_neg_2]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hlo_107 : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have h_loc_9352 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ exponent_pair_condition_1 i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact not_exponent_relation_zero_left i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(mem_degree_window_iff_1 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have h_loc_22283 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ ArithmeticProductHypotheses i₁ i₂ κ μ := by
    intro κ hκ hS' hp hle_121
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hle_121; exact hp (degree_eq_pivot_exponent hle_121)
    · exact hS' (mem_filter.2 ⟨(mem_degree_window_iff_1 κ).2 ⟨by omega, hκ⟩, hle_121⟩)
  have h_loc_16994 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → differential_coefficient_eval.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [h_loc_24646 hp, zero_polynomial_coeff]
    · exact (h_loc_12506 hp κ hκ).2 hne' (h_loc_22283 κ hκ hS' hp)
  have hJ2 : polynomial_congruence m (aeval Φ' T) (bounded_projection_weight + E) := by
    intro κ hκ
    rw [h_loc_18213 κ hκ, coeff_add', hlo_107]
    by_cases h_loc_18710 : κ ∈ S
    · rw [ite_eq_left h_loc_18710, h_mem_158 κ h_loc_18710, he]; ring
    · rw [ite_eq_right h_loc_18710, add_zero, h_loc_23030 κ hκ (h_loc_9352 κ hκ h_loc_18710)]
      by_cases h_arg_4065 : κ = μ
      · rw [ite_eq_left h_arg_4065, h_arg_4065, h_loc_17259]
        by_cases hp : pure
        · rw [h_loc_24646 hp, zero_polynomial_coeff]; simp [lead, hp]; ring
        · rw [(h_loc_12506 hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right h_arg_4065, h_loc_16994 κ hκ h_loc_18710 h_arg_4065, h_ne_208 κ h_loc_18710 h_arg_4065]; simp
  have h_loc_15266 : polynomial_congruence m T (W + aeval G' E) := by
    have h1 : polynomial_congruence m T (aeval G' (aeval Φ' T)) := polynomial_congruence_symm (h_loc_3878.2 T).2
    have h2 : polynomial_congruence m (aeval G' (aeval Φ' T)) (aeval G' (bounded_projection_weight + E)) := polynomial_congruence_aeval_1 hne_106 hJ2
    have h3 : polynomial_congruence m (aeval G' (bounded_projection_weight + E)) (W + aeval G' E) := by
      rw [map_add]; exact polynomial_congruence_add (h_loc_3878.2 W).2 (polynomial_congruence_refl m _)
    exact polynomial_congruence_trans h1 (polynomial_congruence_trans h2 h3)
  have h_loc_17655 : ∀ ν, ι ((aeval Φ (taylor_hom_subst s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, pointed_extension_power_series_relation]
  have h_loc_14188 : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h_loc_19071 : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (mem_degree_window_iff_1 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have h_loc_8449 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [witt_constraint_polynomials, RingHom.mem_ker]
    apply h_inj_60
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constant_coeff_taylor_substitution, ← constantCoeff_map, ← hT, ← constant_coeff_aeval_of_zero_constant h_loc_3015,
        constantCoeff_eq]
    rw [h, h_loc_18213 0 h_loc_14188, h_loc_16994 0 h_loc_14188 h_loc_19071 h_loc_8449, h_ne_208 0 h_loc_19071 h_loc_8449]
    simp
  ·
    apply h_inj_60
    rw [h_loc_17655, h_loc_18213 μ hμm, h_loc_17259]
    by_cases hp : pure
    · rw [h_loc_24646 hp, zero_polynomial_coeff, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(h_loc_12506 hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hle_121
    have h_loc_12526 : ν ∉ S := fun h => hle_121 (mem_filter.1 h).2
    have h_mem_876 := ((mem_degree_window_iff_1 ν).1 hν).2
    apply h_inj_60
    rw [h_loc_17655, h_loc_18213 ν h_mem_876, h_loc_16994 ν h_mem_876 h_loc_12526 hne', h_ne_208 ν h_loc_12526 hne']
    simp
  ·
    intro κ hκ
    have hc : (((taylor_hom_subst s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← h_loc_15266 κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have h_le_6141 : weighted_polynomial_height ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (weighted_height_substitution_le ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => weighted_height_glued_bound N ℓ hℓ h_ne_zero_861 h_le_3501 (by omega) i) hK1).trans
        (normalized_log_discriminant_bound par_101 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hlo_107] at hν'
        split_ifs at hν' with h_loc_12526
        · exact ((mem_degree_window_iff_1 ν).1 (mem_filter.1 h_loc_12526).1).2
        · exact absurd rfl hν'
      · rw [hlo_107]; split_ifs
        · exact h_le_1166 ν
        · rw [house_zero_3]; exact (Real.exp_pos β).le
    have h_loc_17401 : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (house_int_cast_le_1 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact house_one_le
    have h_loc_15176 := weighted_height_pivot_bound ℓ A eva_108 μ Γ h_le_296 h_le_5140 h_le_6858
    have h_loc_9582 : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have h_le_5972 : weighted_polynomial_height ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (weighted_norm_mul_le_1 _ _ _).trans ?_
      have h_lt_325 : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc weighted_polynomial_height ℓ (C (ι ((M : 𝓞 F) * lead))) * weighted_polynomial_height ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((weighted_height_constant_le_house _ _).trans h_loc_17401) (h_loc_15176.trans ?_)
              (polynomial_bound_nonneg_1 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h_loc_9582 (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ weighted_polynomial_height ℓ W + weighted_polynomial_height ℓ (aeval G' E) :=
          add_le_add (weighted_coefficient_bound _ _ _) (weighted_coefficient_bound _ _ _)
      _ ≤ _ := add_le_add h_le_5972 h_le_6141

theorem number_field_polynomial_criterion_alt : arithmetic_polynomial_separation := arithmetic_polynomial_separation_holds

end w_arith.AllDegreesForm_1
