import P.Curves_M28213

noncomputable section

open Set Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open BoxMeasureSpace

private lemma ordered_roots_injective {D : ℕ} (R : OrderedRootData D) (b : Isn_100 D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma eval_prod_linear_factors_1 {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma roots_product_iff_union {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← eval_prod_linear_factors_1, h, eval_mul, mul_eq_zero, eval_prod_linear_factors_1, eval_prod_linear_factors_1]

private lemma roots_ne_of_separable_product {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro intermediate_valuation_condition_holds_2
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (eval_prod_linear_factors_1 a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (eval_prod_linear_factors_1 x _).2 ⟨l, intermediate_valuation_condition_holds_2.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem polynomial_finset_condition : core_assertion := by
  intro hc hj wed_100 k d n hk entry_bound_and_exists_pullback
  classical
  obtain ⟨R⟩ := hc.polynomial_finset_eq_1 (d + 2)
  obtain ⟨R'⟩ := hc.polynomial_finset_eq_1 (d + n + 2)
  obtain ⟨S⟩ := hc.continuous_polynomial_eq k (d + 2) hk
  choose ε hε using fun u : BoxMeasureSpace.Num_100 k (d + 2) => hc.polynomial_property k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : InvariantPairApproximation k (d + 2) n → Isn_100 (d + n + 2) := fun u => ⟨mem_and_valuation_lt_one_of_specialization _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have height_bound_prod : ∀ u : InvariantPairApproximation k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.has_100.exists_integral_polynomial_simple_root i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : monic_of_monic_specializations (joined u).1 = _ := R'.prod (joined u)
    have h2 : monic_of_monic_specializations u.1.1.2 = _ := R.prod u.has_100.exists_integral_polynomial_simple_root
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : InvariantPairApproximation k (d + 2) n,
      ((∏ i, (X - C (R.y u.has_100.exists_integral_polynomial_simple_root i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← height_bound_prod u, ← R'.prod (joined u)]
    exact (joined u).2
  have h_loc_650 : ∀ (u : InvariantPairApproximation k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.has_100.exists_integral_polynomial_simple_root i :=
    fun u i => (roots_product_iff_union (height_bound_prod u) _).2 (Or.inl ⟨i, rfl⟩)
  have h_loc_10251 : ∀ (u : InvariantPairApproximation k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (roots_product_iff_union (height_bound_prod u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ degree_budget using h_loc_650
  choose m hm using h_loc_10251
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.has_100.exists_integral_polynomial_simple_root hii'
    simp only at this
    rw [← degree_budget u i, ← degree_budget u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose level_coordinate_comparison hvx using fun (u : InvariantPairApproximation k (d + 2) n) l =>
    (wed_100 k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : InvariantPairApproximation k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.has_100 h.choose
    else if h' : ∃ l, m u l = p then s(level_coordinate_comparison u h'.choose, level_coordinate_comparison u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply roots_ne_of_separable_product (hsep u) i l
    rw [← degree_budget, ← hm, h]
  have h_inj_166 : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have h_loc_13479 : ∀ u i, ε' u (j₀ u i) = ε u.has_100 i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have h_loc_10510 : ∀ u l, ε' u (m u l) = s(level_coordinate_comparison u l, level_coordinate_comparison u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [h_inj_166 u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, prime_matrix_condition_of_siegel_geometry := entry_bound_and_exists_pullback, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => degree_budget u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, level_coordinate_comparison u l, hvx u l, h_loc_10510 u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (roots_product_iff_union (height_bound_prod u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, ordered_roots_injective R' _ ((degree_budget u i).trans hi)⟩ hp
      · exact ⟨l, ordered_roots_injective R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨h_loc_13479 u i, (hε u.has_100).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [h_loc_10510]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
