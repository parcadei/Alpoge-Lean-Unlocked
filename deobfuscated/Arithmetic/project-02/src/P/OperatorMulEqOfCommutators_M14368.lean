import P.SubmoduleLimitModel_M79422
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialSubfield
open MvPolynomial
open scoped Classical

theorem exists_complex_preimage_of_is_algebraic {K : Type} [Field K] [Algebra ℂ K] {x : K} (hx : IsAlgebraic ℂ x) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  have hi : IsIntegral ℂ x := hx.isIntegral
  have h : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have hm : (minpoly ℂ x).leadingCoeff = 1 := (minpoly.monic hi).leadingCoeff
  have : Polynomial.aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hm, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at this
  exact ⟨-(minpoly ℂ x).coeff 0, by rw [map_neg]; exact this⟩

theorem transcendental_of_not_complex {K : Type} [Field K] [Algebra ℂ K] {x : K}
    (h : ∀ c : ℂ, x ≠ algebraMap ℂ K c) : Transcendental ℂ x := fun ha =>
  let ⟨c, hc⟩ := exists_complex_preimage_of_is_algebraic ha; h c hc

theorem aeval_pair_eq_eval_two {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] f = ((finSuccEquiv ℂ 1) f).eval₂ (aeval fun _ : Fin 1 => b).toRingHom a := by
  have : (aeval ![a, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K).toRingHom =
      (Polynomial.eval₂RingHom (aeval fun _ : Fin 1 => b).toRingHom a).comp
        (finSuccEquiv ℂ 1).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := RingHom.congr_fun (finSuccEquiv_comp_C_eq_C (R := ℂ) 1) r
      have h2 : (finSuccEquiv ℂ 1) (C r) = Polynomial.C (C r) := by
        rw [← h1]; simp
      simp [h2]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · obtain rfl := Subsingleton.elim j 0
        have hX : (finSuccEquiv ℂ 1) (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        simp [hX]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* K => φ f) this

abbrev ope_100 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_rename_swap {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename ope_100 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ ope_100 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducible_rename_pair {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename ope_100 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ ope_100).toMulEquiv).2 hG

theorem rename_twice_eq_self (f : MvPolynomial (Fin 2) ℂ) : rename ope_100 (rename ope_100 f) = f := by
  rw [rename_rename]
  have : (ope_100 ∘ ope_100 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem dvd_of_rename_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : rename ope_100 G ∣ rename ope_100 H) : G ∣ H := by
  have := map_dvd (rename ope_100 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [rename_twice_eq_self, rename_twice_eq_self] at this

theorem dyadic_valuation_eq {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem variable_sub_constant_ne_zero (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem degree_of_other_variable_sub_const (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem degree_of_le_of_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

theorem coefficient_product_eq_indicator_mul (a : ℂ) (i j : ℕ) : (C a * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
  simp [X_pow_eq_monomial, C_mul_monomial]

theorem single_add_single_eq_iff (i j : ℕ) (s : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = s ↔ i = s 0 ∧ j = s 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩
    ext k; fin_cases k <;> simp

theorem coeff_truncated_bivariate (D : ℕ) (y : ℕ × ℕ → ℂ) (s : Fin 2 →₀ ℕ) :
    (cont_diff_and_polynomial_of_linear_generators D y).coeff s = if s 0 ≤ D ∧ s 1 ≤ D then y (s 0, s 1) else 0 := by
  simp only [cont_diff_and_polynomial_of_linear_generators, coeff_sum, coefficient_product_eq_indicator_mul, coeff_monomial, single_add_single_eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single (s 0, s 1)]
    · simp
    · rintro ⟨i, j⟩ _ eva_108
      rw [if_neg]
      rintro ⟨rfl, rfl⟩; exact eva_108 rfl
    · intro hn; exfalso; apply hn
      simp only [Finset.mem_product, Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hm
    simp only [Finset.mem_product, Finset.mem_range] at hm
    rw [if_neg]
    rintro ⟨rfl, rfl⟩; exact h ⟨by omega, by omega⟩

theorem linear_generator_polynomial_congr {D : ℕ} {y y' : ℕ × ℕ → ℂ} (h : ∀ i j, i ≤ D → j ≤ D → y (i, j) = y' (i, j)) :
    cont_diff_and_polynomial_of_linear_generators D y = cont_diff_and_polynomial_of_linear_generators D y' := by
  ext s; rw [coeff_truncated_bivariate, coeff_truncated_bivariate]; split_ifs with hs
  · exact h _ _ hs.1 hs.2
  · rfl

theorem conjugate_period_lattice_of_compatible_1 (s : Fin 2 →₀ ℕ) : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by
  ext k; fin_cases k <;> rfl

theorem polynomial_from_coefficients (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h : ∀ j, p.degreeOf j ≤ D) :
    cont_diff_and_polynomial_of_linear_generators D (fun m => p.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p := by
  ext s
  rw [coeff_truncated_bivariate]
  split_ifs with hs
  · simp only [conjugate_period_lattice_of_compatible_1]
  · symm
    by_contra eva_108
    have hmem : s ∈ p.support := mem_support_iff.2 eva_108
    apply hs
    exact ⟨(monomial_le_degreeOf 0 hmem).trans (h 0), (monomial_le_degreeOf 1 hmem).trans (h 1)⟩

theorem degree_of_bivariate_le (D : ℕ) (y : ℕ × ℕ → ℂ) (j : Fin 2) : (cont_diff_and_polynomial_of_linear_generators D y).degreeOf j ≤ D := by
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff, coeff_truncated_bivariate] at hs
  split_ifs at hs with h
  · fin_cases j
    · exact h.1
    · exact h.2
  · exact absurd rfl hs

theorem interpolant_eval_zero (D : ℕ) (y : ℕ × ℕ → ℂ) : eval 0 (cont_diff_and_polynomial_of_linear_generators D y) = y (0, 0) := by
  rw [MvPolynomial.eval_zero, constantCoeff_eq, coeff_truncated_bivariate]
  simp

end w_arith.EffectiveForm_1.PolynomialSubfield
