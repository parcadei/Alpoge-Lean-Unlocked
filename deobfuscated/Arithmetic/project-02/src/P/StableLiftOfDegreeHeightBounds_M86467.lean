import P.TransferOfSurjectiveReindexing_M53535
import P.ValuationCriterionOfPolynomialBounds_M59996
import P.ModelLiftingPrinciples_M62453
import P.AbelianHeightGaloisBound_M74468
import P.LogHeightIntLeOfAbsLe_M59062
import P.EffectiveFormBoundMono_M84519
import P.AlgOfSizeMono_M52072
import P.BoundedExtensionConditionHolds_M42768
import P.AlgOfSizeMono_M66905
import P.AbsoluteValueExtensionLaws_M08817
import P.RatCastMemAndVal_M19669
import P.ValuationProductConditionHolds_M05400
import P.InvMulPowIdentity_M99378
import P.ValEqHomOfMem_M62239
import P.JacobianEqLogDerivFirst_M90624
import P.PlaceValZero_M44814
import P.ValuationBoundOfCurveExpansion_M24198
import P.PointComplexityBoundAntitone_M32862
import P.PlaceValZero_M11512

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition residue_model_polynomial_vector_condition

theorem rational_place_sum_of_iterated_jump {G₀ G : ℕ → ℕ} (t : GrowthDualityHypotheses G) (le : ∀ b, G₀ b ≤ G b) (frames : degree_height_bound_condition G₀ G₀) :
    RationalPlaceSumHypotheses (jump_1 (jump_1 (jump_1 (jump_1 G)))) := by
  have h₀ := t.good
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have h₃ := h₂.jump_1
  have pl := absolute_value_extension_laws_1
  have fr : StableLiftFamily G^[99 ^ 0] fun H => degree_height_bound_condition H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1 ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have exists_ring_realization_of_stabilizer := h₀.stable_lift_family_succ 0 fun _ h => effective_faltings_coset_bound_holds _ _ h
  have norm_leading_coeff_mul_le := h₀.stable_lift_family_succ 0 fun _ h => Field.lifted_local_condition_holds _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0)
  have prime_condition_of_exponent_one := h₀.stable_lift_family_succ 0 fun _ h =>
    valuation_bound_lift_holds t.integral_submodule_data _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 0) (t.prime_condition_change_point.at h₀ 0) (t.der_100.at h₀ 0)
  have exists_residue_hom := h₀.stable_lift_family_succ 1 fun _ h => Field.lift_radial_finite_bound _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 1) (exists_ring_realization_of_stabilizer.at h₀ 1)
  have filtered_prime_power_condition := h₀.stable_lift_family_succ 1 fun _ h => HeightTransfer_1.field_absolute_bound_of_lift _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 1) (norm_leading_coeff_mul_le.at h₀ 1)
  have admissible_weight_valuation_bound_1 := h₀.stable_lift_family_succ 2 fun _ h => Moc_101.bounded_extension_condition_holds _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 2) (exists_residue_hom.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.stable_lift_family_succ 2 fun _ h => extension_height_bound_1 pl _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 2) (filtered_prime_power_condition.at h₀ 2)
  have fs := h₀.stable_lift_family_succ 3 fun _ h => (valuation_product_condition_holds_2 pl _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 3) (t.global_valuation_condition_holds_1.at h₀ 3)).1 (admissible_weight_valuation_bound_1.at h₀ 3)
  have sh := h₀.stable_lift_family_succ 3 fun _ h => valuation_normalization_holds_1 _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 3) (t.global_valuation_condition_holds_1.at h₀ 3) (pt.at h₀ 3)
  have transformed_chart_value := h₀.stable_lift_family_succ (P := fun H => valuation_growth_principle H (· = 1)) 4 fun _ h =>
    valuation_integrality _ _ h (t.exists_bihomogeneous_coordinates.at h₀ 4) (sh.at h₀ 4) (prime_condition_of_exponent_one.at h₀ 4)
  have l₁ := t.exists_bihomogeneous_coordinates.next h₀
  have c₁ := t.global_valuation_condition_holds_1.next h₀
  have transfer_definable_iff_from_distinguished_model := h₁.stable_lift_family_succ 0 fun _ h => ArithmeticValuations.valuation_chain_reduction_holds t.dual t.ext t.valuation_polynomial_condition_29 _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.is_algebraic_of_is_integral_adjoin.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.stable_lift_family_succ 1 fun _ h => ArithmeticValuations.place_extension pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (transfer_definable_iff_from_distinguished_model.at h₁ 1)
  have derivation_residue_set := h₁.stable_lift_of_theta_locus (P := fun H => valuation_growth_principle H fun _ => True) fun _ h => integral_submodule_lift pl _ _ h ((transformed_chart_value.next h₀).at h₁ 0)
  have bounded_relation_complexity_of_section_coordinate := h₂.stable_lift_family_succ 0 fun _ h => place_number_field_valuation_condition pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (derivation_residue_set.at h₂ 0)
  exact ⟨absolute_value_extension_laws_of_completeness pl, DenseRationalPlaceSystem.absolute_value_condition_6,
    DenseRationalPlaceSystem.absolute_value_of_dedekind DenseRationalPlaceSystem.abelian_height_galois_bound DenseRationalPlaceSystem.absolute_value_condition_6, Curves_1.model_lifting_principles_1.dedekind_number_field_data,
    ((pa.next h₁).next h₂).next h₃, (bounded_relation_complexity_of_section_coordinate.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem stable_lift_of_degree_height_bounds (e : residue_model_polynomial_vector_condition.ModelLiftingPrinciples) (p : Cone.ModelLiftingPrinciples) {G₀ G : ℕ → ℕ} (h₀ : Num_100 G) (h_le_7118 : ∀ b, G₀ b ≤ G b)
    (frames : degree_height_bound_condition G₀ G₀) : StableLiftFamily (jump_1^[10] G) function_field_height_of_differential_exactness := by
  have t := valuation_criterion_of_polynomial_bounds_1 (h₀.prime_power_window_iterate_jump_1 3) fun _ h => effective_bound_condition_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_7118 b).trans (h₀.iterate_jump_le_add 0 3 b)).trans ((h₀.prime_power_window_iterate_jump_1 3).le_jump_of_two_iterate_bounds b)
  have exists_ring_model_of_product_independence : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [exists_ring_model_of_product_independence]
  generalize jump_1 (jump_1^[3] G) = H at t le
  have h₄ := t.good
  exact stable_lift_double_jump t p h₄.jump_1.jump_1.jump_1.jump_1 (fun b => (((h₄.le_jump_of_two_iterate_bounds b).trans (h₄.jump_1.le_jump_of_two_iterate_bounds b)).trans
    (h₄.jump_1.jump_1.le_jump_of_two_iterate_bounds b)).trans (h₄.jump_1.jump_1.jump_1.le_jump_of_two_iterate_bounds b)) (rational_place_sum_of_iterated_jump t le frames) (stable_lift_family_of_lifting_principles t e p)

end w_arith.PolynomialLinearAlgebra_1.Cone
