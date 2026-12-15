module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial

namespace MvPolynomialDivisibility

def complex_monomial (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def projective_coefficient (f : BinaryPolynomial_1) (i j : ℕ) : ℚ := f.coeff (complex_monomial i j)

lemma binary_monomial_first (i j : ℕ) : complex_monomial i j 0 = i := by simp [complex_monomial]

lemma binary_monomial_second (i j : ℕ) : complex_monomial i j 1 = j := by simp [complex_monomial]

lemma binary_exponent_eq_monomial (m : Fin 2 →₀ ℕ) : m = complex_monomial (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [complex_monomial]

lemma finite_conjugates_of_integral_tuple {f : BinaryPolynomial_1} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma eval_affine_binary_polynomial {f : BinaryPolynomial_1} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = projective_coefficient f 2 0 * x 0 ^ 2 + projective_coefficient f 1 1 * (x 0 * x 1) + projective_coefficient f 0 2 * x 1 ^ 2 +
      projective_coefficient f 1 0 * x 0 + projective_coefficient f 0 1 * x 1 + projective_coefficient f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => complex_monomial p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [binary_monomial_first, binary_monomial_second] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => complex_monomial p.1 p.2) := by
    intro m hm
    have h := finite_conjugates_of_integral_tuple hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (binary_exponent_eq_monomial m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, projective_coefficient, binary_monomial_first, binary_monomial_second]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma degree_of_le_one_of_sq_coeff_zero {f : BinaryPolynomial_1} (hf : f.totalDegree ≤ 2) (h : projective_coefficient f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := finite_conjugates_of_integral_tuple hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [binary_exponent_eq_monomial m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def finite_polynomial_system_estimate (w : ℚ) : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma shear_swap_apply (w : ℚ) (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq (finite_polynomial_system_estimate w) z = (w * z.1 + z.2, z.1) := by
  simp [energy_gap_le_perturbed_norm_sq, finite_polynomial_system_estimate, ev]

lemma eval_polynomial_linear_substitution (w : ℚ) (f : BinaryPolynomial_1) (x : Fin 2 → ℚ) :
    eval x (finite_polynomial_system_estimate w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (finite_polynomial_system_estimate w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma degree_first_quadratic_second (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : BinaryPolynomial_1).degreeOf 0 = 0 := by
  have hX : (X 1 : BinaryPolynomial_1).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma degree_of_affine_le_one (p q : BinaryPolynomial_1) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma binary_value_of_quadratic_root {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS : AdmissibleScale S) (w : ℚ)
    (hw : projective_coefficient f 2 0 * w ^ 2 + projective_coefficient f 1 1 * w + projective_coefficient f 0 2 = 0) : binary_value_condition_2 f S := by
  refine ⟨finite_polynomial_system_estimate w, 0, by simp [shear_swap_apply], ?_, ?_⟩
  · have heq : finite_polynomial_system_estimate w f = X 0 * (C (2 * projective_coefficient f 2 0 * w + projective_coefficient f 1 1) * X 1 +
          C (projective_coefficient f 1 0 * w + projective_coefficient f 0 1)) +
        (C (projective_coefficient f 2 0) * X 1 ^ 2 + C (projective_coefficient f 1 0) * X 1 + C (projective_coefficient f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_polynomial_linear_substitution, eval_affine_binary_polynomial hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply degree_of_affine_le_one _ _ _ (degree_first_quadratic_second _ _ _)
    have := degree_first_quadratic_second 0 (2 * projective_coefficient f 2 0 * w + projective_coefficient f 1 1)
      (projective_coefficient f 1 0 * w + projective_coefficient f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [shear_swap_apply]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma complex_realization_of_discriminant {f : BinaryPolynomial_1} (hf : f.totalDegree ≤ 2) (ha : projective_coefficient f 2 0 ≠ 0)
    (hD : ¬ IsSquare (projective_coefficient f 1 1 ^ 2 - 4 * projective_coefficient f 2 0 * projective_coefficient f 0 2)) : complex_realization_condition f := by
  set a := projective_coefficient f 2 0 with ha'
  set b := projective_coefficient f 1 1 with hb'
  set c := projective_coefficient f 0 2 with hc'
  set d := projective_coefficient f 1 0 with hd'
  set e := projective_coefficient f 0 1 with lie_bracket_eq_zero_of_ne
  set g := projective_coefficient f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with h_arg_1973
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [eval_affine_binary_polynomial hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [h_arg_1973, hL]
    ring

end MvPolynomialDivisibility

open MvPolynomialDivisibility in
theorem laurent_degree_subgroup : polynomial_values_bound := by
  intro f S hf hS
  by_cases ha : projective_coefficient f 2 0 = 0
  · exact Or.inr (Or.inr (degree_of_le_one_of_sq_coeff_zero hf ha))
  by_cases hD : IsSquare (projective_coefficient f 1 1 ^ 2 - 4 * projective_coefficient f 2 0 * projective_coefficient f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (binary_value_of_quadratic_root hf hS ((r - projective_coefficient f 1 1) / (2 * projective_coefficient f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (complex_realization_of_discriminant hf ha hD))
end w_arith.Deduction_1.BinaryValues_1
