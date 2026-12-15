import P.LocalBoundAeval_M11120

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators

open w_arith.IntermediateFieldIndependence_2

private theorem eq_of_ne_common_fin_two {i lt separating_coordinates_smul : Fin 2} (eva_108 : lt ≠ separating_coordinates_smul) (hi : i ≠ separating_coordinates_smul) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases separating_coordinates_smul <;> simp_all

private theorem eval_separating_polynomial {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt separating_coordinates_smul : Fin 2}
    (eva_108 : lt ≠ separating_coordinates_smul) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (binary_polynomial_as_iterated separating_coordinates_smul g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w separating_coordinates_smul) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [binary_polynomial_as_iterated, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [binary_polynomial_as_iterated, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [binary_polynomial_as_iterated, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = separating_coordinates_smul
    · subst hi
      simp
    · have intermediate_valuation_condition_holds_2 := eq_of_ne_common_fin_two eva_108 hi
      subst intermediate_valuation_condition_holds_2
      simp [hi]

private theorem pderiv_specialization_2 {k : Type} [Field k] (separating_coordinates_smul : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (binary_polynomial_as_iterated separating_coordinates_smul g) = binary_polynomial_as_iterated separating_coordinates_smul (MvPolynomial.pderiv separating_coordinates_smul g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [binary_polynomial_as_iterated, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [binary_polynomial_as_iterated, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [binary_polynomial_as_iterated, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = separating_coordinates_smul
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem place_aeval {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    (hL : Bou_101) (P : Place_1 k K) {x : K} (hx : P.finrank_le_sum_local_contributions 0 x) (q : Polynomial k) :
    P.finrank_le_sum_local_contributions 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.constant_regular_at_place hL.field_algebra_condition c, P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.has_value_at_add hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.to_add_valuation_1 k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 ih.1 hx, ih.2]
    exact ⟨by simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 ih.1 hx, rfl⟩

theorem binary_relation_of_monic_equation {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (lt separating_coordinates_smul : Fin 2) (eva_108 : lt ≠ separating_coordinates_smul) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (h_monic_17 : (binary_polynomial_as_iterated separating_coordinates_smul g).Monic)
    (exists_weighted_homogeneous_monic_relation : ((binary_polynomial_as_iterated separating_coordinates_smul g).natDegree : ℤ) = (hol_100 k (v lt)).divisor_degree_1)
    (hgen : IntermediateField.adjoin k {v lt, v separating_coordinates_smul} = ⊤)
    (hreg : ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 0 (v lt) → Q.finrank_le_sum_local_contributions 0 (v separating_coordinates_smul))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : Place_1 k F, ∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : Place_1 k F, (∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : Place_1 k F, (∀ i, Q'.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv separating_coordinates_smul g) = 0 →
      Q.finrank_le_sum_local_contributions 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨h_arg_12322, h_loc_12523⟩ := hL.integer_intermediate_condition k F _ hF0
  obtain ⟨-, hpd⟩ := hL.divisor_degree_1 k F (v lt) hnc
  set fixed_subfield : IntermediateField k F := IntermediateField.adjoin k {v lt} with h_arg_149
  have := h_arg_12322
  have := h_loc_12523
  obtain ⟨t0, exc_101⟩ : ∃ t0 : fixed_subfield, algebraMap fixed_subfield F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (binary_polynomial_as_iterated separating_coordinates_smul g).natDegree = Module.finrank fixed_subfield F := by exact_mod_cast exists_weighted_homogeneous_monic_relation.trans hpd
  obtain ⟨H, h_arg_11003⟩ : ∃ H : Polynomial fixed_subfield, H = (binary_polynomial_as_iterated separating_coordinates_smul g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, h_arg_9333⟩ :
      ∃ h0 : Polynomial k, h0 = (binary_polynomial_as_iterated separating_coordinates_smul g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have h_monic_20 : H.Monic := h_arg_11003 ▸ h_monic_17.map _
  have h_loc_10253 : H.natDegree = Module.finrank fixed_subfield F := by rw [h_arg_11003, h_monic_17.natDegree_map, hn]
  have hcomp : (algebraMap fixed_subfield F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← exc_101]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k fixed_subfield F) t0 q).symm
  have hHs : Polynomial.aeval (v separating_coordinates_smul) H = 0 := by
    rw [h_arg_11003, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval_separating_polynomial eva_108 v g, hg]
  have h_loc_9456 : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have h_loc_12527 : h0.eval (p separating_coordinates_smul) = 0 := by
    rw [h_arg_9333, Polynomial.eval_map, eval_separating_polynomial eva_108 p g, h_loc_9456, hp]
  have h_loc_17793 : MvPolynomial.eval p (MvPolynomial.pderiv separating_coordinates_smul g) = 0 →
      (Polynomial.derivative h0).eval (p separating_coordinates_smul) = 0 := by
    intro hd
    rw [h_arg_9333, Polynomial.derivative_map, pderiv_specialization_2, Polynomial.eval_map,
      eval_separating_polynomial eva_108 p, h_loc_9456, hd]
  have hint : IsIntegral fixed_subfield (v separating_coordinates_smul) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin fixed_subfield {v separating_coordinates_smul} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v separating_coordinates_smul} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have stable_subspace_of_commuting_span : (minpoly fixed_subfield (v separating_coordinates_smul)).natDegree = Module.finrank fixed_subfield F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have h_loc_11012 : H = minpoly fixed_subfield (v separating_coordinates_smul) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_monic_20
      (minpoly.dvd fixed_subfield _ hHs) (by rw [h_loc_10253, stable_subspace_of_commuting_span])
  have hχs : Polynomial.aeval (v separating_coordinates_smul) (LinearMap.mulLeft fixed_subfield (v separating_coordinates_smul)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft fixed_subfield (v separating_coordinates_smul))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul fixed_subfield F) (v separating_coordinates_smul)
      (LinearMap.mulLeft fixed_subfield (v separating_coordinates_smul)).charpoly
    have h3 := congrArg (fun f : Module.End fixed_subfield F => f 1) (h2.symm.trans h1)
    simpa using h3
  have h_loc_7562 : (LinearMap.mulLeft fixed_subfield (v separating_coordinates_smul)).charpoly = H := by
    rw [h_loc_11012]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd fixed_subfield _ hχs)
      (by rw [LinearMap.charpoly_natDegree, stable_subspace_of_commuting_span])
  obtain ⟨u0, h_arg_1210⟩ : ∃ u0 : fixed_subfield, u0 = t0 - algebraMap k fixed_subfield (p lt) := ⟨_, rfl⟩
  have h_loc_13504 : algebraMap fixed_subfield F u0 = v lt - algebraMap k F (p lt) := by
    rw [h_arg_1210, map_sub, exc_101, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_13504
    exact hu h_loc_13504.symm
  have h_ne_zero_45 : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at exc_101
    exact hnc 0 (by rw [map_zero, exc_101])
  have h_loc_3218 : ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 1 (v lt - algebraMap k F (p lt)) → (Q.rank_preserving_evaluation_bound fixed_subfield).finrank_le_sum_local_contributions 1 u0 := by
    intro Q hQ
    have h1 := (Q.filtration_iff_le_valuation hu).mp hQ
    rw [← h_loc_13504, hL.algebra_extension_condition_1 k fixed_subfield F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.rank_preserving_evaluation_bound fixed_subfield).valuation_pow_degree_le_of_total_degree_le u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.exists_integral_tuple_nonvanishing fixed_subfield) : (0 : ℤ) ≤ _)]
  have height_linear_forms_le : ∀ Q : Place_1 k F, (Q.rank_preserving_evaluation_bound fixed_subfield).finrank_le_sum_local_contributions 1 u0 → Q.exists_integral_tuple_nonvanishing fixed_subfield ≠ 0 →
      Q.finrank_le_sum_local_contributions 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← h_loc_13504, hL.algebra_extension_condition_1 k fixed_subfield F Q u0 hu0]
    have h1 := ((Q.rank_preserving_evaluation_bound fixed_subfield).filtration_iff_le_valuation hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.exists_integral_tuple_nonvanishing fixed_subfield := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : Place_1 k fixed_subfield, P0.finrank_le_sum_local_contributions 1 u0 → P0.finrank_le_sum_local_contributions 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [h_arg_1210] at h
    refine ⟨?_, P0.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 h⟩
    have e : t0 = (t0 - algebraMap k fixed_subfield (p lt)) + algebraMap k fixed_subfield (p lt) := by ring
    rw [e]
    exact hL.to_add_valuation_1 k fixed_subfield P0 0 _ _ (P0.place_order_antitone (by norm_num) h) (P0.constant_regular_at_place hL.field_algebra_condition _)
  have h_loc_2722 : ∀ Q : Place_1 k F, (Q.rank_preserving_evaluation_bound fixed_subfield).finrank_le_sum_local_contributions 1 u0 → Q.finrank_le_sum_local_contributions 0 (v separating_coordinates_smul) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.rank_preserving_evaluation_bound fixed_subfield).filtration_iff_le_valuation h_ne_zero_45).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← exc_101, hL.algebra_extension_condition_1 k fixed_subfield F Q t0 h_ne_zero_45]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : Place_1 k fixed_subfield, P0.finrank_le_sum_local_contributions 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨has_independent_restrictions, com_102⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (place_aeval hL P0 has_independent_restrictions ((binary_polynomial_as_iterated separating_coordinates_smul g).coeff i)).2
      rw [com_102] at h1
      rw [h_arg_11003, h_arg_9333, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [h_arg_9333, h_arg_11003, h_monic_17.natDegree_map, h_monic_17.natDegree_map]
    omega
  have h_loc_9098 : ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 1 (v lt - algebraMap k F (p lt)) →
      Q.finrank_le_sum_local_contributions 1 (v separating_coordinates_smul - algebraMap k F (p separating_coordinates_smul)) → ∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = separating_coordinates_smul
    · subst hi
      exact h2
    · rw [eq_of_ne_common_fin_two eva_108 hi]
      exact h1
  have h_le_5527 : ∀ P0 : Place_1 k fixed_subfield, P0.finrank_le_sum_local_contributions 1 u0 → ∃ S : Finset (Place_1 k F),
      (∀ Q, Q.rank_preserving_evaluation_bound fixed_subfield = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v separating_coordinates_smul))) ^ Q.exists_integral_tuple_nonvanishing fixed_subfield := by
    intro P0 hP
    obtain ⟨S, hS, -, height_bound_prod⟩ := hL.finite_set_condition_8 k fixed_subfield F P0 (v separating_coordinates_smul)
      (fun Q hQ => h_loc_2722 Q (by rw [hQ]; exact hP))
    rw [h_loc_7562, hLHS P0 hP] at height_bound_prod
    exact ⟨S, hS, height_bound_prod⟩
  refine ⟨?_, ?_⟩
  ·
    have house_zero_2 : ∃ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : Place_1 k F, Q.valuation_pow_degree_le_of_total_degree_le (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [Place_1.finrank_le_sum_local_contributions, not_or, not_le] at h
        omega
      have h_loc_23654 : ∃ Q : Place_1 k F, Q.valuation_pow_degree_le_of_total_degree_le (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.field_algebra_condition_20 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨entry_condition, h_ne_zero_368⟩ := h_loc_23654
      have h_loc_21260 := hL.algebra_condition_12 k F _ hu
      simp only [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum] at h_loc_21260
      have hmem : entry_condition ∈ (hol_100 k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hL.algebraic_relation hu entry_condition]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, holomorphic_order_eq_valuation_exponent hL.algebraic_relation hu entry_condition] at h_loc_21260
      have h_mem_588 : ∑ x ∈ (hol_100 k (v lt - algebraMap k F (p lt))).support.erase entry_condition,
          (hol_100 k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [holomorphic_order_eq_valuation_exponent hL.algebraic_relation hu Q]; exact hle Q
      omega
    obtain ⟨has_maximal_galois_displacement, h_loc_3705⟩ := house_zero_2
    have hP := h_loc_3218 has_maximal_galois_displacement h_loc_3705
    obtain ⟨S, hS, height_bound_prod⟩ := h_le_5527 _ hP
    have h := congrArg (Polynomial.eval (p separating_coordinates_smul)) height_bound_prod
    rw [h_loc_12527, Polynomial.eval_prod] at h
    obtain ⟨Q, h_lt_508, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.exists_integral_tuple_nonvanishing fixed_subfield ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have wed_100 : Q.val (v separating_coordinates_smul) = p separating_coordinates_smul := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.rank_preserving_evaluation_bound fixed_subfield).finrank_le_sum_local_contributions 1 u0 := by rw [(hS Q).mpr h_lt_508]; exact hP
    refine ⟨Q, h_loc_9098 Q (height_linear_forms_le Q hPQ hr) ?_⟩
    have h2 := Q.sub_residue_mem_next hL.field_extension_condition_31 (h_loc_2722 Q hPQ)
    rwa [wed_100] at h2
  ·
    intro Q hQ huniq has_deriv_at_radial_eval
    have hP := h_loc_3218 Q (hQ lt)
    obtain ⟨S, hS, height_bound_prod⟩ := h_le_5527 _ hP
    have h_lt_508 : Q ∈ S := (hS Q).mp rfl
    have h_loc_18550 : Q.val (v separating_coordinates_smul) = p separating_coordinates_smul :=
      Q.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (hQ separating_coordinates_smul)
    rw [← Finset.mul_prod_erase S _ h_lt_508, h_loc_18550] at height_bound_prod
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v separating_coordinates_smul))) ^ Q'.exists_integral_tuple_nonvanishing fixed_subfield).eval (p separating_coordinates_smul) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.exists_integral_tuple_nonvanishing fixed_subfield = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro wed_100
      have hv' : Q'.val (v separating_coordinates_smul) = p separating_coordinates_smul := (sub_eq_zero.mp wed_100).symm
      obtain ⟨hne', h_mem_1716⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.rank_preserving_evaluation_bound fixed_subfield).finrank_le_sum_local_contributions 1 u0 := by rw [(hS Q').mpr h_mem_1716]; exact hP
      have h2 := Q'.sub_residue_mem_next hL.field_extension_condition_31 (h_loc_2722 Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (h_loc_9098 Q' (height_linear_forms_le Q' hPQ hr) h2))
    have rea_104 : 2 ≤ Q.exists_integral_tuple_nonvanishing fixed_subfield := by
      by_contra hlt
      have h_mem_2233 : Q.exists_integral_tuple_nonvanishing fixed_subfield = 0 ∨ Q.exists_integral_tuple_nonvanishing fixed_subfield = 1 := by omega
      rcases h_mem_2233 with h | h
      · rw [h, pow_zero, one_mul] at height_bound_prod
        rw [height_bound_prod] at h_loc_12527
        exact hR h_loc_12527
      · have hd := h_loc_17793 has_deriv_at_radial_eval
        rw [height_bound_prod, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← h_loc_13504, hL.algebra_extension_condition_1 k fixed_subfield F Q u0 hu0]
    have h1 := ((Q.rank_preserving_evaluation_bound fixed_subfield).filtration_iff_le_valuation hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.exists_integral_tuple_nonvanishing fixed_subfield := by exact_mod_cast rea_104
    nlinarith

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators
