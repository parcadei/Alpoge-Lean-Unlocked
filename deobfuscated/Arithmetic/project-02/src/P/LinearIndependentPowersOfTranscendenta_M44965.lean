import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem pole_divisor_apply (int_109 : finite_place_support) {y : F} (hy : y ≠ 0) (P : Place_1 k F) :
    element_cartier_divisor k y P = max 0 (-(P.valuation_pow_degree_le_of_total_degree_le y)) := by
  unfold element_cartier_divisor
  refine CartierDivisor.divisor_of_function_apply _ ((int_109 k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [IsCurveFunctionField k F] in
private theorem linear_independent_powers_of_transcendental {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem adjoin_valuation_criterion_1 : valuation_extension_condition_174 := by
  intro hN hI hF hS hM _ _ _ int_109 _ k F _ _ _ _ x hx
  obtain ⟨trace_bound_of_entry_bounds, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : CartierDivisor k F := ∑ i, element_cartier_divisor k (u i : F)
  have h_le_822 : ∀ (P : Place_1 k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.valuation_pow_degree_le_of_total_degree_le (u i))) ≤ C P := by
    intro P i
    rw [← pole_divisor_apply int_109 (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => element_cartier_divisor k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [pole_divisor_apply int_109 (hu0 i') P]
    exact le_max_left _ _
  have analytic_geometry : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [pole_divisor_apply int_109 (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (h_le_822 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.finrank_adjoin_le_card_of_galois_labels, fun r => ?_⟩
  set A := (r : ℤ) • element_cartier_divisor k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ galois_double_theta_translate k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.valuation_exponent_pow hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pole_divisor_apply int_109 hx0 P]
    have hc := h_le_822 P i
    have hui := le_max_right 0 (-(P.valuation_pow_degree_le_of_total_degree_le (u i)))
    rcases le_total 0 (P.valuation_pow_degree_le_of_total_degree_le x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := galois_double_theta_translate k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have ten_101 : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (linear_independent_powers_of_transcendental trace_bound_of_entry_bounds).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have height_bound_prod := linearIndependent_smul ten_101 u.linearIndependent
  have wed_100 : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert height_bound_prod using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := wed_100.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have exists_square_parameter_configuration := hS k F A (A + C) (le_add_of_nonneg_right analytic_geometry)
  rw [add_sub_cancel_left] at exists_square_parameter_configuration
  have h_loc_11165 : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at h_loc_11165
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end w_arith.IntermediateFieldIndependence_2
