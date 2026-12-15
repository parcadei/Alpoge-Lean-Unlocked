import P.IntermediatePolynomialMatrixBound_M19524

noncomputable section

namespace w_arith.EffectiveForm_1.FiniteMatrices_2

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 FiniteMatrix_1
open ValuedFieldExtensions_5.RingExpr (valuation_constant valuation_scale exists_finite_valuation_neighborhood)

variable {P : Type} [Pol_100 P] {V : P → Type} (al : PolynomialPullbackAxioms) (local_congruence_of_intertwining : RationalSpanRules) (tr : PolynomialBoundPullback) (mm : projective_image_intermediate_field_condition)
  {S : P → ValuativeRankOneBounds}

theorem rank_bound_size_eq_sum (T : ValuativeRankOneBounds) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : SublatticeShiftAndTailConditions S)
include hS

theorem exists_product_coeff_of_bounded_degree : SublatticeShiftAndTailConditions fun π => (S π).g := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem bounded_sum_initial_index : SublatticeShiftAndTailConditions fun π => (S π).n₀ := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem bounded_sum_first_dimension : SublatticeShiftAndTailConditions fun π => (S π).n₁ := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem is_term_binary_apply : SublatticeShiftAndTailConditions fun π => (S π).A := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem coordinate_field_condition_matrix : SublatticeShiftAndTailConditions fun π => (S π).m := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem residue_approximation_of_discrete_norm : SublatticeShiftAndTailConditions fun π => (S π).s := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem exists_transformed_matrix_data : SublatticeShiftAndTailConditions fun π => (S π).r := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem matrix_family_bounded_sum : SublatticeShiftAndTailConditions fun π => (S π).M := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem bounded_sum_auxiliary_parameter : SublatticeShiftAndTailConditions fun π => (S π).M' := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega
theorem bounded_sum_first_parameter : SublatticeShiftAndTailConditions fun π => (S π).M₁ := hS.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega

theorem bounded_sum_absolute_value_dim {w : P → ℕ} (hw : SublatticeShiftAndTailConditions w) : SublatticeShiftAndTailConditions fun π => dim (S π).g (w π) := ((SublatticeShiftAndTailConditions.const 2).mul hw).fg_adjoin_and_is_transcendence_basis.mul (exists_product_coeff_of_bounded_degree hS).fg_adjoin_and_is_transcendence_basis
theorem bounded_sum_combined_index : SublatticeShiftAndTailConditions fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((SublatticeShiftAndTailConditions.const 2).mul (bounded_sum_initial_index hS)).add (bounded_sum_first_dimension hS)).fg_adjoin_and_is_transcendence_basis
theorem bounded_sum_affine_indices : SublatticeShiftAndTailConditions fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((SublatticeShiftAndTailConditions.const 2).mul (bounded_sum_initial_index hS)).add (bounded_sum_first_dimension hS)).add (.const 1)

theorem compatible_pairing_cone_growth : subgroup_growth_condition fun π => CompatiblePairingCone (S π) :=
  ((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_initial_index hS))).witt_filtration_finset_prod ((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_initial_index hS))).witt_filtration_finset_prod (subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_first_dimension hS))))).pol_100
    (((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (.const 2))).witt_filtration_finset_prod (subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_combined_index hS)))).pol_100 (subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS))))

theorem subgroup_growth_of_index_family : subgroup_growth_condition fun π => pairing_cone_parameter_indices (S π) :=
  (subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (.const 2))).pol_100 ((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_combined_index hS))).witt_filtration_finset_prod
    (((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS))).subgroup_growth_imp (compatible_pairing_cone_growth hS)).witt_filtration_finset_prod (subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS)))))

end

variable (z : ∀ π, OppositeUnipotentFactorization (V π) (S π)) (ν : P → ℕ)

include al

theorem parametric_bihomogeneous_relations (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, CompatiblePairingCone (S π)) :
    NaturalScalarFamilyCondition V fun π τ => ((z π).map τ.φ).exists_finite_bihomogeneous_relations (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).exists_finite_bihomogeneous_relations (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).exists_finite_bihomogeneous_relations (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [OppositeUnipotentFactorization.exists_finite_bihomogeneous_relations, OppositeUnipotentFactorization.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact parametric_polynomial_ite al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem parametric_polynomial_value_tests (hS : SublatticeShiftAndTailConditions S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, pairing_cone_parameter_indices (S π)) :
    NaturalScalarFamilyCondition V fun π τ => ((z π).map τ.φ).enumerate_value_tests (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).enumerate_value_tests (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [OppositeUnipotentFactorization.enumerate_value_tests, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact parametric_polynomial_ite al _ al.one al.zero
  · exact al.det ((bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS)).comp hρ) fun _ _ ρ' _ j => parametric_polynomial_matrix_entry al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).exists_finite_bihomogeneous_relations (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (parametric_bihomogeneous_relations al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem parametric_polynomial_generator_bound (hS : SublatticeShiftAndTailConditions S) (t : ∀ π, CompatiblePairingCone (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    NaturalScalarFamilyCondition V fun π τ => ((z π).map τ.φ).exists_geometric_bound_of_generators (ν π) (t π) (j π) := by
  simp only [OppositeUnipotentFactorization.exists_geometric_bound_of_generators]
  exact al.div (al.det (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS)) fun _ _ ρ _ l => parametric_matrix_entry_condition al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (parametric_bihomogeneous_relations al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include local_congruence_of_intertwining

theorem rational_adjoint_span_log_terms (m : P → ℕ → ℕ) (j : P → ℕ) (hm : SublatticeShiftAndTailConditions fun π => m π (j π)) (t : ∀ π, CompatiblePairingCone (S π)) :
    Mat_100 V fun π τ => ((z π).map τ.φ).log_terms_le_fractional_powers τ.v (m π) (j π) (t π) :=
  local_congruence_of_intertwining.elim (f := fun π τ t => ((z π).map τ.φ).log_terms_le_fractional_powers τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => local_congruence_of_intertwining.inv (local_congruence_of_intertwining.pow (local_congruence_of_intertwining.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    local_congruence_of_intertwining.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).log_terms_le_fractional_powers τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => local_congruence_of_intertwining.inv (local_congruence_of_intertwining.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => local_congruence_of_intertwining.zero

include tr in
theorem even_four_point_wronskian (hS : SublatticeShiftAndTailConditions S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : SublatticeShiftAndTailConditions c) (hm : ∀ π j, m π j ≤ c π) :
    EvenFourPointInequality V fun π τ => ((z π).map τ.φ).wronskian_bounds_of_group_data τ.v (ν π) (m π) :=
  tr.log (local_congruence_of_intertwining.max local_congruence_of_intertwining.one (local_congruence_of_intertwining.many
    (I := fun π => CompatiblePairingCone (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).exists_geometric_bound_of_generators (ν π) x.1 x.2) * ((z π).map τ.φ).log_terms_le_fractional_powers τ.v (m π) x.2.1 x.1)
    ((compatible_pairing_cone_growth hS).witt_filtration_finset_prod ((subgroup_growth_condition.fin (bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS))).subgroup_growth_condition_subtype _)) fun _ _ ρ hρ x => local_congruence_of_intertwining.mul
      (local_congruence_of_intertwining.atom (parametric_polynomial_generator_bound al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (rational_adjoint_span_log_terms al local_congruence_of_intertwining (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).hei_100 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem rational_adjoint_span_coordinate_weight (hS : SublatticeShiftAndTailConditions S) (t : ∀ π, pairing_cone_parameter_indices (S π)) : Mat_100 V fun π τ => ((z π).map τ.φ).polynomial_parameter_weight τ.v (ν π) (t π) :=
  local_congruence_of_intertwining.elim (f := fun π τ t => ((z π).map τ.φ).polynomial_parameter_weight τ.v (ν π) t) t (fun _ _ _ _ _ => local_congruence_of_intertwining.one) fun _ _ ρ hρ _ =>
    local_congruence_of_intertwining.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).exists_finite_bihomogeneous_relations (ν (ρ π))) (fun _ _ => 1)
      ((bounded_sum_absolute_value_dim hS (bounded_sum_affine_indices hS)).comp hρ) (compatible_pairing_cone_growth (hS.comp hρ)) (fun _ _ ρ' _ j =>
        parametric_bihomogeneous_relations al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => local_congruence_of_intertwining.one).1

include tr

theorem even_four_point_specialization (hS : SublatticeShiftAndTailConditions S) : EvenFourPointInequality V fun π τ => ((z π).map τ.φ).exists_aeval_compatible_specialization τ.v (ν π) :=
  tr.log (local_congruence_of_intertwining.max local_congruence_of_intertwining.one (local_congruence_of_intertwining.many (f := fun π τ a => exists_finite_valuation_neighborhood τ.v (((z π).map τ.φ).enumerate_value_tests (ν π))
    (((z π).map τ.φ).polynomial_parameter_weight τ.v (ν π)) (((z π).map τ.φ).p a)) (subgroup_growth_condition.fin (exists_transformed_matrix_data hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).enumerate_value_tests (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).polynomial_parameter_weight τ.v (ν (ρ π)))
        ((bounded_sum_absolute_value_dim hS (.const 2)).comp hρ) (subgroup_growth_of_index_family (hS.comp hρ))
        (fun _ _ ρ' h_loc_17569 j => parametric_polynomial_value_tests al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp h_loc_17569))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' h_loc_17569 j => rational_adjoint_span_coordinate_weight al local_congruence_of_intertwining mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp h_loc_17569)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨subgroup_growth_condition.fin ((bounded_sum_absolute_value_dim hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end w_arith.EffectiveForm_1.FiniteMatrices_2
