module
public import P.PairedCoordinateIndices_M43223

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Module Polynomial IntermediateField
open scoped Polynomial.Bivariate

private theorem coeff_bivariate_equiv {R : Type*} [CommSemiring R] (G : R[X][Y]) (m : Fin 2 →₀ ℕ) :
    (Bivariate.equivMvPolynomial R G).coeff m = (G.coeff (m 1)).coeff (m 0) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial i a =>
      have hm : Bivariate.equivMvPolynomial R (monomial j (monomial i a)) =
          MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_mul, map_pow,
          map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
          Bivariate.equivMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      have hs : Finsupp.single 0 i + Finsupp.single 1 j = m ↔ i = m 0 ∧ j = m 1 := by
        constructor
        · rintro rfl
          simp
        · rintro ⟨rfl, rfl⟩
          ext k
          fin_cases k <;> simp
      rw [hm, MvPolynomial.coeff_monomial, coeff_monomial]
      simp only [hs]
      by_cases h2 : j = m 1 <;> simp [h2, coeff_monomial, and_comm]

theorem bivariate_height_le_square_mul {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {x y : K}
    {G : F[X][Y]} (h : PlaneFunctionFieldPresentation x y G) {n : ℕ} (hn : bivariate_total_degree_le_1 n G) {B : ℝ}
    (hB : ∀ i j, ht ((G.coeff j).coeff i) ≤ B) : bounded_extension_condition_2 F K n ((n + 1) ^ 2 * B) := by
  have := h.finite_dimensional_of_algebraic_subextension
  have hirr : Irreducible G := by
    refine h.monic.irreducible_of_irreducible_map
      (aeval (AdjoinSimple.gen F x) : F[X] →ₐ[F] F⟮x⟯).toRingHom G ?_
    rw [← h.monic_relation_over_simple_extension]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  have hB0 : 0 ≤ B := (ht_nonneg_of_number_field _).trans (hB 0 0)
  have hcard : (Bivariate.equivMvPolynomial F G).support.card ≤ (n + 1) ^ 2 := by
    calc _ ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (fun m hm => ?_) fun m _ m' _ hmm => ?_
          · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_bivariate_equiv] at hm
            have := hn _ _ hm
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
            omega
          · simp only [Prod.mk.injEq] at hmm
            ext k
            fin_cases k
            exacts [hmm.1, hmm.2]
      _ = (n + 1) ^ 2 := by simp [sq]
  refine ⟨![x, y], Bivariate.equivMvPolynomial F G, ?_, (MulEquiv.irreducible_iff _).2 hirr, ?_, ?_, ?_⟩
  · rw [Matrix.range_cons_cons_empty]
    exact h.adjoin_eq_top_of_consecutive_orders
  · have hc : (MvPolynomial.aeval ![x, y]).comp
        (Bivariate.equivMvPolynomial F : F[X][Y] →ₐ[F] MvPolynomial (Fin 2) F) = aevalAeval x y := by
      ext <;> simp
    exact (DFunLike.congr_fun hc G).trans h.aeval_eq_zero
  · refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, coeff_bivariate_equiv] at hm
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    exact hn _ _ hm
  · calc _ ≤ ∑ _m ∈ (Bivariate.equivMvPolynomial F G).support, B :=
          Finset.sum_le_sum fun m _ => by rw [coeff_bivariate_equiv]; exact hB _ _
      _ ≤ (n + 1) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

private theorem bounded_extension_condition_2.mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : bounded_extension_condition_2 F K n B) (hB : B ≤ B') : bounded_extension_condition_2 F K n B' := by
  obtain ⟨z, G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, G, h1, h2, h3, h4, h5.trans hB⟩

private theorem section_bound_of_polynomial_condition {g d : ℕ} (hg : 2 ≤ g) {c : ℕ}
    (la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)) : ∃ C : ℝ,
      ∀ (X : ApproximateRootTranslations g d) (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K), X.BoundedSectionGenerators J e →
        (∃ G, X.labelled_polynomial_condition e la G) → bounded_extension_condition_2 X.F X.K (8 * g - 8) (C * max 1 J) := by
  by_contra hcon
  push Not at hcon
  choose X J e he hG hno using fun n : ℕ => hcon n
  obtain ⟨G, -, -, h_le_351⟩ := exists_labelled_polynomial_1 hg he hG
  obtain ⟨C0, -, hC⟩ := compatible_sections_subring.height_map_iterated_coeff_le G
  obtain ⟨o, ho⟩ := exists_nat_ge ((((8 * g - 8 : ℕ) : ℝ) + 1) ^ 2 * C0)
  refine hno o ((bivariate_height_le_square_mul (h_le_351 o).coordinate_data_of_field_condition ((h_le_351 o).of_forall_coeff_eval hg)
    fun i j => hC i j o).mono ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ho (zero_le_one.trans (le_max_left _ _))

theorem section_bound_of_generators {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : ApproximateRootTranslations g d) (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K), X.BoundedSectionGenerators J e →
      bounded_extension_condition_2 X.F X.K (8 * g - 8) (C * max 1 J) := by
  choose C hC using fun la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (8 * (8 * g - 8) ^ 4 + 1) =>
    section_bound_of_polynomial_condition hg la
  refine ⟨∑ la, max 0 (C la), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun X J e he => ?_⟩
  obtain ⟨la, -, G, -, hG, -⟩ := ApproximateRootTranslations.exists_related_labelled_polynomials (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  refine (hC la X J e he ⟨G, hG⟩).mono (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _)))
  exact (le_max_right 0 (C la)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ la))

end w_arith.scalar_extension_condition_1
