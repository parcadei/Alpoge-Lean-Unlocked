import P.ExistsGluedResidueData_M97681

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma house_zero_4 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma house_one_3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def truncated_series_seminorm (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma series_seminorm_eq_sum (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    truncated_series_seminorm ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [house_zero_4]

private lemma power_series_bound_nonneg (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ truncated_series_seminorm ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma weighted_coeff_le_seminorm (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ truncated_series_seminorm ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [house_zero_4] using power_series_bound_nonneg ℓ η

private lemma truncated_seminorm_zero (ℓ : ℝ) : truncated_series_seminorm ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [truncated_series_seminorm]

private lemma truncated_seminorm_triangle_inequality (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    truncated_series_seminorm ℓ (p + q) ≤ truncated_series_seminorm ℓ p + truncated_series_seminorm ℓ q := by
  classical
  rw [series_seminorm_eq_sum ℓ (S := p.support ∪ q.support) support_add,
    series_seminorm_eq_sum ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    series_seminorm_eq_sum ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma truncated_seminorm_sum_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    truncated_series_seminorm ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, truncated_series_seminorm ℓ (f i) :=
  Finset.le_sum_of_subadditive (truncated_series_seminorm ℓ) (truncated_seminorm_zero ℓ).le (truncated_seminorm_triangle_inequality ℓ) s f

private lemma monomial_seminorm_bound (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    truncated_series_seminorm ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [series_seminorm_eq_sum ℓ support_monomial_subset]
  simp

private lemma truncated_seminorm_mul_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    truncated_series_seminorm ℓ (p * q) ≤ truncated_series_seminorm ℓ p * truncated_series_seminorm ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (truncated_seminorm_sum_le ℓ _ _).trans ?_
  rw [truncated_series_seminorm, truncated_series_seminorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (truncated_seminorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (monomial_seminorm_bound ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma truncated_seminorm_one (ℓ : ℝ) : truncated_series_seminorm ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, series_seminorm_eq_sum ℓ support_monomial_subset]
  simp [house_one_3]

private lemma truncated_seminorm_prod_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    truncated_series_seminorm ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, truncated_series_seminorm ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncated_seminorm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (truncated_seminorm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (power_series_bound_nonneg ℓ _))

private lemma truncated_seminorm_pow_le (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    truncated_series_seminorm ℓ (p ^ n) ≤ truncated_series_seminorm ℓ p ^ n := by
  induction n with
  | zero => simp [truncated_seminorm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (truncated_seminorm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (power_series_bound_nonneg ℓ _))

private lemma truncated_series_seminorm_const_le (ℓ : ℝ) (a : 𝓞 F) :
    truncated_series_seminorm ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (monomial_seminorm_bound ℓ _ _).trans ?_
  simp

private lemma truncated_seminorm_variable_le (ℓ : ℝ) (i : Fin r) :
    truncated_series_seminorm ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (monomial_seminorm_bound ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [house_one_3]

private lemma exponent_le_of_total_degree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma degree_le_mul_of_mem_support {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => exponent_le_of_total_degree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_support_le_of_homogeneous {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (exponent_le_of_total_degree h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma succ_pow_le_exp_mul (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma seminorm_taylor_subst_le {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    truncated_series_seminorm ℓ (taylor_hom_subst s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have coefficient_linear_map_3 : ∀ i, truncated_series_seminorm ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := truncated_series_seminorm_const_le (r := r) ℓ (s i)
    have h2 := truncated_seminorm_variable_le (F := F) ℓ i
    linarith [truncated_seminorm_triangle_inequality ℓ (C (s i)) (X i), hs i]
  rw [taylor_hom_subst, aeval_def, eval₂_eq']
  refine (truncated_seminorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (truncated_seminorm_mul_le ℓ _ _).trans ?_
  have hconst : truncated_series_seminorm ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (truncated_series_seminorm_const_le ℓ _).trans ?_
    simp
  have height_bound_prod : truncated_series_seminorm ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (truncated_seminorm_prod_le ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => power_series_bound_nonneg ℓ _)
      (fun i _ => (truncated_seminorm_pow_le ℓ _ _).trans
        (pow_le_pow_left₀ (power_series_bound_nonneg ℓ _) (coefficient_linear_map_3 i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst height_bound_prod (power_series_bound_nonneg ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma integral_bound_taylor_subst {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : integral_polynomial_growth_condition ℓ k P B) : integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, h_loc_16179⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_loc_16179 0)
  intro ν _
  refine (weighted_coeff_le_seminorm ℓ _ ν).trans ((seminorm_taylor_subst_le hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := two_pow_le_exp (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (h_loc_16179 μ) (pow_le_pow_right₀ one_le_two (degree_le_mul_of_mem_support exists_weighted_homogeneous_monic_relation hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact succ_pow_le_exp_mul k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma polynomial_growth_mul_2 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : integral_polynomial_growth_condition ℓ k P B) (hP' : integral_polynomial_growth_condition ℓ k' P' B') :
    integral_polynomial_growth_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨exists_weighted_homogeneous_monic_relation, h_loc_16179⟩ := hP
  obtain ⟨h_le_2070, h_loc_10576⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_loc_16179 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_loc_10576 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (exists_weighted_homogeneous_monic_relation i) (h_le_2070 i)), fun ν => ?_⟩
  have h_loc_5629 : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (h_loc_16179 _) (h_loc_10576 _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have h_loc_11165 : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (card_support_le_of_homogeneous exists_weighted_homogeneous_monic_relation)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum h_loc_5629
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact succ_pow_le_exp_mul k r

private def indicator_exponent (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma finset_indicator_apply (J : Finset (Fin r)) (i : Fin r) :
    indicator_exponent J i = if i ∈ J then 1 else 0 := by
  simp [indicator_exponent]

private lemma subset_exponent_injective :
    Function.Injective (indicator_exponent (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [finset_indicator_apply] at this
  split_ifs at this <;> simp_all

private lemma subset_exponent_degree (J : Finset (Fin r)) :
    (indicator_exponent J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [finset_indicator_apply]

omit [NumberField F] in
private lemma aeval_subset_monomial (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (indicator_exponent J) a) = (a : 𝓞 F) * phased_period_coordinate s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phased_period_coordinate, finset_indicator_apply, pow_ite, Finset.prod_ite_mem]

private lemma coeff_sum_monomial_eq_or_zero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, indicator_exponent J = μ ∧
        (∑ J', monomial (indicator_exponent J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (indicator_exponent J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, indicator_exponent J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [subset_exponent_injective.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show indicator_exponent J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma exists_polynomial_of_weighted_coeffs (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : all_support_weights_le ℓ c B) : ∃ P, integral_polynomial_growth_condition ℓ 1 P B ∧ aeval s P = value_1 s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (indicator_exponent J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases coeff_sum_monomial_eq_or_zero c μ with ⟨J, rfl, -⟩ | h
    · rw [finset_indicator_apply]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases coeff_sum_monomial_eq_or_zero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, subset_exponent_degree]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, value_1]
    exact Finset.sum_congr rfl fun J _ => aeval_subset_monomial s J (c J)

theorem polynomial_growth_mul_and_value_realization : number_field_polynomial_height_condition_5 := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => integral_bound_taylor_subst hs hP, fun P P' hP hP' => polynomial_growth_mul_2 hP hP',
    fun c hc => exists_polynomial_of_weighted_coeffs s hc⟩

theorem polynomial_height_condition_holds_7 : number_field_polynomial_height_condition_5 := polynomial_growth_mul_and_value_realization

end w_arith.AllDegreesForm_1
