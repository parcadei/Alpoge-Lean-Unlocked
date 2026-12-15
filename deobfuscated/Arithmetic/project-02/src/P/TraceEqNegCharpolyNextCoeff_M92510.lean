import P.PlaceAeval_M66565

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped Classical

namespace ValuedPolynomialExtensions_4

theorem trace_eq_neg_charpoly_next_coeff {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end ValuedPolynomialExtensions_4

open ValuedPolynomialExtensions_4 in
theorem valuation_restriction_criterion_2 : vanishing_bound_abs_value_bound := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (k := k) (F := K)
  have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := K)
  have h_loc_11483 : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨extension_size_le, -⟩ := hC.integer_intermediate_condition k K k⟮X.x⟯ h_loc_11483
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with h_arg_11927
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have is_unit_of_matrix_base_change : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have mem_bot_of_is_algebraic : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← is_unit_of_matrix_base_change, h, map_zero]
  have : IsCurveFunctionField k (RatFunc k) := (hC.rational_field_condition_5 k).1
  obtain ⟨-, hex, -⟩ := hC.rational_field_condition k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : SemilinearFieldEquiv k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : Place_1 k L := P₀.eventually_siegel_family_estimate ψ with h_loc_20177
  have hPc : P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k L c) = 1 := by
    have h := (hC.intermediate_algebra_condition k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have h_loc_25201 : ∀ P' : Place_1 k L, P'.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.intermediate_algebra_condition k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, h_arg_11927, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.eventually_siegel_family_estimate ψ.symm).eventually_siegel_family_estimate ψ := (Place_1.transport_symm_transport ψ P').symm
      _ = P := by rw [huniq _ h]
  have h_loc_3218 : ∀ Q : Place_1 k K, Q.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c) → Q.rank_preserving_evaluation_bound L = P ∧ Q.exists_integral_tuple_nonvanishing L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.algebra_extension_condition_1 k L K Q _ mem_bot_of_is_algebraic
    rw [is_unit_of_matrix_base_change, h1] at h2
    have hr : ((Q.exists_integral_tuple_nonvanishing L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.rank_preserving_evaluation_bound L).valuation_pow_degree_le_of_total_degree_le (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨h_loc_25201 _ ho, by exact_mod_cast hr⟩
  have height_linear_forms_le : ∀ Q : Place_1 k K, Q.rank_preserving_evaluation_bound L = P → Q.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.algebra_extension_condition_1 k L K Q _ mem_bot_of_is_algebraic
    rw [is_unit_of_matrix_base_change, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.exists_integral_tuple_nonvanishing L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K c)⁻¹ := Q.inverse_local_contribution hC (hxc c) h2
      have h_loc_23023 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.field_algebra_condition_4 k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, is_unit_of_matrix_base_change]
        exact h_loc_23023
      have has_independent_restrictions := (hC.field_algebra_condition_4 k L P _).1 hPR
      rw [P.filtration_iff_le_valuation (inv_ne_zero mem_bot_of_is_algebraic), P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 mem_bot_of_is_algebraic, hPc] at has_independent_restrictions
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : Place_1 k K, Q.rank_preserving_evaluation_bound L = P → Q.finrank_le_sum_local_contributions 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (height_linear_forms_le Q hQ)).1
  obtain ⟨S, hS, h_loc_16179, exists_mvpolynomial_of_bivariate⟩ := hC.finite_set_condition_8 k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.finite_coefficient_condition k L K P
  have analytic_condition_12 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have h_loc_2301 : ∀ Q ∈ S, Q.exists_integral_tuple_nonvanishing L = 1 := fun Q hQ => (h_loc_3218 Q (height_linear_forms_le Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, analytic_condition_12, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (h_loc_2301 Q hQ).symm
  have exists_weighted_homogeneous_monic_relation : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have height_bound_prod : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.exists_integral_tuple_nonvanishing L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [h_loc_2301 Q hQ, pow_one]
  rw [height_bound_prod, exists_weighted_homogeneous_monic_relation] at exists_mvpolynomial_of_bivariate
  have co_mul_vec_eq_map_of_real_mul_vec := congrArg (fun p => p.coeff (finrank L K - 1)) exists_mvpolynomial_of_bivariate
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at co_mul_vec_eq_map_of_real_mul_vec
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at co_mul_vec_eq_map_of_real_mul_vec
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have trace_bound_of_entry_bounds := trace_eq_neg_charpoly_next_coeff (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), exists_weighted_homogeneous_monic_relation] at trace_bound_of_entry_bounds
  have hIs : aeval g (trdeg_of_independent_coordinate_polynomials X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (trdeg_of_independent_coordinate_polynomials X φ).eval c = P.val (aeval g (trdeg_of_independent_coordinate_polynomials X φ)) := (place_aeval hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, trace_bound_of_entry_bounds]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.val_flip_signs hC (h_loc_16179 _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [co_mul_vec_eq_map_of_real_mul_vec, hnc, neg_neg]
    _ = ∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (h_loc_3218 Q h).1, fun h => height_linear_forms_le Q ((hS Q).2 h)⟩).symm

end w_arith.ValuedFieldExtensions_5.Val
