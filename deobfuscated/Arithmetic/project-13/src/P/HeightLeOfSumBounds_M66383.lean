import P.ExistsGluedResidueData_M97681
import P.IdealEstimateLinearIndependence_M77753

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def finset_multi_index (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def subset_polynomial_1 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finset_multi_index J) 1

private def multilinear_polynomial_map : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ subset_polynomial_1

private theorem finset_multi_index_apply (J : Finset (Fin r)) (i : Fin r) :
    finset_multi_index J i = if i ∈ J then 1 else 0 := by
  simp [finset_multi_index, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem finset_multi_index_injective : Function.Injective (finset_multi_index (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finset_multi_index_apply] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem degree_finset_multi_index (J : Finset (Fin r)) : (finset_multi_index J).degree = J.card := by
  simp [finset_multi_index, map_sum, Finsupp.degree_single]

private theorem subset_polynomial_singleton (i : Fin r) : subset_polynomial_1 {i} = X i := by
  simp [subset_polynomial_1, finset_multi_index, X]

private theorem aeval_subset_polynomial (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (subset_polynomial_1 J) = ∏ i ∈ J, s i := by
  rw [subset_polynomial_1, finset_multi_index, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aeval_multilinear_polynomial (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (multilinear_polynomial_map c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [multilinear_polynomial_map, Fintype.linearCombination_apply, map_sum, aeval_subset_polynomial]

private theorem value_eq_sum_over_extensions (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    value_1 s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [value_1, phased_period_coordinate, zsmul_eq_mul]

private theorem coeff_sum_monomial_eq_or_zero (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (multilinear_polynomial_map c).coeff (finset_multi_index J) = c J := by
  rw [multilinear_polynomial_map, Fintype.linearCombination_apply, coeff_sum]
  simp only [subset_polynomial_1, coeff_smul, coeff_monomial, smul_eq_mul, finset_multi_index_injective.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem multilinear_coeff_eq_zero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finset_multi_index J ≠ μ) : (multilinear_polynomial_map c).coeff μ = 0 := by
  rw [multilinear_polynomial_map, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [subset_polynomial_1, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem multilinear_coeff_exp_bound {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : all_support_weights_le ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((multilinear_polynomial_map c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finset_multi_index J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [coeff_sum_monomial_eq_or_zero, degree_finset_multi_index]
    exact hc J
  · push Not at h
    simp [multilinear_coeff_eq_zero c μ h, hB]

private def tangent_minor_polynomial (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  subset_polynomial_1 p.1 * subset_polynomial_1 p.2 - multilinear_polynomial_map (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem nsmul_tangent_minor_mem_span (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • tangent_minor_polynomial s σ p ∈ Ideal.span (Set.range (tangent_minor_polynomial s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem tangent_minor_mem_constraints [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (multilinear_polynomial_map (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    tangent_minor_polynomial s σ p ∈ witt_constraint_polynomials s := by
  rw [witt_constraint_polynomials, RingHom.mem_ker]
  simp [tangent_minor_polynomial, hσ, aeval_subset_polynomial]

private theorem exists_multilinear_remainder (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - multilinear_polynomial_map c ∈ Ideal.span (Set.range (tangent_minor_polynomial s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : multilinear_polynomial_map (r := r) (Pi.single ∅ a) = C a := by
      simp [multilinear_polynomial_map, Fintype.linearCombination_apply_single, subset_polynomial_1, finset_multi_index,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : multilinear_polynomial_map c * X i -
        multilinear_polynomial_map (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • tangent_minor_polynomial s σ (J, {i}) := by
      simp only [tangent_minor_polynomial, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← subset_polynomial_singleton, multilinear_polynomial_map, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - multilinear_polynomial_map (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - multilinear_polynomial_map c) * X i + ∑ J, c J • tangent_minor_polynomial s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => nsmul_tangent_minor_mem_span s σ _ _)

private theorem multilinear_mem_tangent_ideal (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (multilinear_polynomial_map c) = 0) :
    multilinear_polynomial_map c ∈ Ideal.span (Set.range (tangent_minor_polynomial s σ)) := by
  have key : multilinear_polynomial_map c = ∑ J, c J • tangent_minor_polynomial s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aeval_multilinear_polynomial, hc, map_zero]
    have h1 : ∑ J, c J • multilinear_polynomial_map (σ (∏ i ∈ J, s i)) =
        multilinear_polynomial_map (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : subset_polynomial_1 (r := r) ∅ = 1 := by simp [subset_polynomial_1, finset_multi_index]
    simp only [tangent_minor_polynomial, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, multilinear_polynomial_map, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => nsmul_tangent_minor_mem_span s σ _ _

private theorem tangent_ideal_eq_witt_constraints [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (multilinear_polynomial_map (σ x)) = x) :
    Ideal.span (Set.range (tangent_minor_polynomial s σ)) = witt_constraint_polynomials s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact tangent_minor_mem_constraints s σ hσ p
  · obtain ⟨c, hc⟩ := exists_multilinear_remainder s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (tangent_minor_polynomial s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact tangent_minor_mem_constraints s σ hσ p) hQ
      rwa [witt_constraint_polynomials, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [witt_constraint_polynomials, RingHom.mem_ker] at hP
    have parabolic_automorphism_and_mul_inv : aeval s (multilinear_polynomial_map c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (multilinear_mem_tangent_ideal s σ c parabolic_automorphism_and_mul_inv)
    rwa [sub_add_cancel] at this

private theorem subset_product_remainder_growth {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : all_support_weights_le ℓ c B) :
    integral_polynomial_growth_condition ℓ 2 (subset_polynomial_1 J * subset_polynomial_1 J' - multilinear_polynomial_map c) (Real.exp (2 * ℓ * r) + B) := by
  have height_bound_prod : subset_polynomial_1 J * subset_polynomial_1 J' = monomial (finset_multi_index J + finset_multi_index J') 1 := by
    simp [subset_polynomial_1]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, height_bound_prod, coeff_monomial] at hμ
    by_cases h : finset_multi_index J + finset_multi_index J' = μ
    · subst h
      simp only [Finsupp.add_apply, finset_multi_index_apply]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finset_multi_index K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finset_multi_index_apply]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (multilinear_coeff_eq_zero c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finset_multi_index J + finset_multi_index J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, degree_finset_multi_index, degree_finset_multi_index]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, height_bound_prod, Int.cast_sub]
    calc _ ≤ (|(((monomial (finset_multi_index J + finset_multi_index J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((multilinear_polynomial_map c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (multilinear_coeff_exp_bound hc hB μ)

private theorem weighted_degree_linear_combination {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, all_support_weights_le ℓ (L i) B) (hA : 0 ≤ A) :
    all_support_weights_le ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem house_prod_le_exp [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem log_discriminant_nonneg_1 [NumberField F] : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem height_le_of_sum_bounds {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (h_loc_24386 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have has_deriv_at_linear_mul_difference : d ≤ d ^ 2 := by nlinarith
  have h_le_389 : R ≤ R ^ 2 := by nlinarith
  have h_mem_842 : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have h_le_8454 : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have h_loc_10886 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ number_field_polynomial_4 (by norm_num)
  have h_le_2079 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ number_field_polynomial_4 (by norm_num)
  have h_le_7576 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem number_field_coefficient_bound_3 : arithmetic_polynomial_of_height_specialization := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := number_field_prime_condition_holds_6 F
  choose L h_loc_24748 h_le_5674 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (multilinear_polynomial_map (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (multilinear_polynomial_map (L i)) = ω i := fun i => by
      rw [aeval_multilinear_polynomial, ← value_eq_sum_over_extensions, h_loc_24748]
    calc aeval s (multilinear_polynomial_map (σ x)) = ((aeval s).toLinearMap ∘ₗ multilinear_polynomial_map)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ multilinear_polynomial_map) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨tangent_minor_polynomial s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact tangent_ideal_eq_witt_constraints s σ hσ
  obtain ⟨hℓ, h_loc_7648, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := independence_constant F
  set R := Real.exp (log_discriminant F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp log_discriminant_nonneg_1
  have double_block_equiv_1 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h_loc_24171 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (matrix_height_constant F) = 6 * d ^ 2 * R ^ 2 := by
      rw [matrix_height_constant, Real.exp_add, Real.exp_log (by unfold degree_exponential_bound; positivity),
        degree_exponential_bound]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change integral_polynomial_growth_condition ℓ 2 (tangent_minor_polynomial s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have h_loc_11165 : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((house_prod_le_exp s hP.norm_embedding_le_mul_height_of_ne_zero J).trans (Real.exp_le_exp.2 (h_loc_11165 J)))
          ((house_prod_le_exp s hP.norm_embedding_le_mul_height_of_ne_zero J').trans (Real.exp_le_exp.2 (h_loc_11165 J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have h_loc_12867 : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : all_support_weights_le ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [h_loc_12867]
    refine weighted_degree_linear_combination _ _ (fun i => hω.abs_repr_le_mul_house x i) (fun i K => (h_le_5674 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [double_block_equiv_1]
    gcongr
    exact hω.norm_embedding_le_mul_height_of_ne_zero i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have exists_mvpolynomial_of_bivariate := subset_product_remainder_growth hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change integral_polynomial_growth_condition ℓ 2 (subset_polynomial_1 J * subset_polynomial_1 J' - multilinear_polynomial_map (σ x)) _
  refine ⟨exists_mvpolynomial_of_bivariate.1, fun μ => (exists_mvpolynomial_of_bivariate.2 μ).trans ?_⟩
  rw [h_loc_24171]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← double_block_equiv_1, Real.exp_le_exp]
    linarith
  have := height_le_of_sum_bounds hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem number_field_degree_estimate_2 : arithmetic_polynomial_of_height_specialization := number_field_coefficient_bound_3

end w_arith.AllDegreesForm_1
