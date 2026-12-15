import P.ExistsUnitScalarLocalFactorization_M91998

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem intermediate_polynomial_criterion : field_polynomial_system := by
  intro ⟨hC, hA⟩ h_loc_16413 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (hB.has_100 F y hy _ _ (pair_one_admissible u).eval_ne_zero_iff_eventually).exists_marked_curve_family _ _ hS.eval_ne_zero_iff_eventually
  obtain ⟨Q', h_loc_6458, h_loc_8733⟩ := (hB.has_100 F y hy _ _ (pair_one_admissible u).eval_ne_zero_iff_eventually).exists_marked_curve_family _ _ hT.eval_ne_zero_iff_eventually
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have eva_108 : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((h_loc_16413 Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair eva_108] at h
    simp only [w, if_pos, if_neg eva_108.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, bracket_quadratic_form_le, h_loc_6458] at hz
  have e : u - algebraic_relation_of_cofinite_specializations Ω c = ∑ s : ({1, u} : Finset F), algebraic_relation_of_cofinite_specializations Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair eva_108]
    simp only [w, if_pos, if_neg eva_108.symm, i₀, i₁, algebraic_relation_of_cofinite_specializations, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := definable_formula_exists_arrays w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := h_loc_8733 w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (h_loc_16413 Ω F).1 _ (pair_one_admissible u)
  have key : ∀ P ∈ (hol_100 Ω (u - algebraic_relation_of_cofinite_specializations Ω c) + exists_monic_division_degree_bound Ω {1, u}).support, P.valuation_pow_degree_le_of_total_degree_le (u - algebraic_relation_of_cofinite_specializations Ω c) = 1 ∧ exists_monic_division_degree_bound Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation a0] at hP
    have def_101 := (P.filtration_iff_le_valuation one_ne_zero).1 ((hC.algebraic_extension_condition_1 Ω F _ _).1 (s1 1 (by simp)) P)
    have ist_100 := (P.filtration_iff_le_valuation h0).1 ((hC.algebraic_extension_condition_1 Ω F _ _).1 (s1 u (by simp)) P)
    have matrix_criterion_of_valuation_reduction : exists_monic_division_degree_bound Ω {1, u} P = 0 ∨ P.valuation_pow_degree_le_of_total_degree_le u = -exists_monic_division_degree_bound Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have parameter_product_le_1 : ¬2 ≤ P.valuation_pow_degree_le_of_total_degree_le (u - algebraic_relation_of_cofinite_specializations Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6] at def_101
    rcases lt_or_ge (P.valuation_pow_degree_le_of_total_degree_le u) 0 with h | h
    · have : P.valuation_pow_degree_le_of_total_degree_le (u - algebraic_relation_of_cofinite_specializations Ω c) = P.valuation_pow_degree_le_of_total_degree_le u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [algebraic_relation_of_cofinite_specializations, h']
        · rw [sub_eq_add_neg, P.order_add_of_order_lt_1 hC h0 (by rwa [P.valuation_neg hC.intermediate_field_polynomial_condition_holds_6, hC.field_algebra_condition Ω F P _ h'])]
      omega
    · have := (P.filtration_iff_le_valuation a0).1 (P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (Or.inr h) (P.constant_regular_at_place hC.field_algebra_condition _))
      omega
  have e1 : hol_100 Ω (u - algebraic_relation_of_cofinite_specializations Ω c) + exists_monic_division_degree_bound Ω {1, u} = ∑ P ∈ (hol_100 Ω (u - algebraic_relation_of_cofinite_specializations Ω c) + exists_monic_division_degree_bound Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [holomorphic_order_eq_valuation_exponent hC.algebraic_relation a0, key P hP])
  generalize (hol_100 Ω (u - algebraic_relation_of_cofinite_specializations Ω c) + exists_monic_division_degree_bound Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have def_101 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at def_101
    rw [(hL.cl _ (pair_one_admissible u)).2, exists_column_choice_for_det_product, hi, def_101]
    simpa [i₀, i₁, P.val_100 hC, P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr (key P hP).1.ge)]
      using b.valuation_algebra_map_le_one c
  rw [show exists_linear_derivation_matrix Ω (fun s : ({1, u} : Finset F) => (s : F)) = exists_monic_division_degree_bound Ω {1, u} from rfl, e1, EquivariantVectorCovectorFamily.divisor_sum_single] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (is_algebraic_of_mem_adjoin_1 K S) hN.1 (absval_matrix_of_finite_lift hT) fun V hV => by
    rw [vanishing_bound_add, hST V hV, vanishing_bound_sub, div_mul_cancel₀ _ (vanishing_bound_ne_zero _ _)]
  have wed_100 := (Inter.weighted_extension_bound.exists_bounded_local_ideal_expansion hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (valuation_at_level (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - algebraic_relation_of_cofinite_specializations Ω c)) 0 with h | h
    · rw [h, ratio_multiplier_zero]
    · exact multiplier_one ▸ fin_104 (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ EquivariantVectorCovectorFamily.exists_unit_scalar_local_factorization b (pair_one_admissible u).eval_ne_zero_iff_eventually w))
  have d3 : (0 : ℝ) ≤ (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels - (exists_monic_division_degree_bound Ω T).finrank_adjoin_le_card_of_galois_labels := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, CartierDivisor.support_partial_degree_add]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (prime_matrix_condition_of_siegel_geometry Ω F)]
  have analytic_complexity_bound : ∀ P, affineHeight_1 L (fun s : S => (s : F)) t P =
      affineHeight_1 L (fun s : T => (s : F)) t P - mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (absval_matrix_of_finite_lift hT) P
    simp only [affineHeight_1, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.valuation_extension_condition_77.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -mul_volume_ball_le_lintegral_of_circle_average φ) (funext fun b => val_131 (z.localized_indicator_weight_sub_eq b).ne' (z'.localized_indicator_weight_sub_eq b).ne')
  simp only [analytic_complexity_bound, Finset.sum_sub_distrib] at a2
  have := mul_nonneg wed_100 d3
  rw [ParameterIdentities.dot_singleton_coordinate hB hST.polynomial_expression_bound_map_of_monomials ParameterIdentities.rfl, dot_singleton_coordinate, map_sub, LinearMap.sub_apply, mul_sub, is_algebraic_of_mem_adjoin_1, is_algebraic_of_mem_adjoin_1, is_algebraic_of_mem_adjoin_1, a2, a3]
  unfold bivariate_polynomial_size exists_monic_division_degree_bound at *
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
