import P.ExistsUniformIntegralSpanBound_M83926
import P.FieldRangeLeOfRatiosGenerate_M81188
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsResidueSpecialization_M84293

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth.IntegralPolynomialRelations_1
open finite_scale_index Matrix PolynomialMethods.K PolynomialMethods.NumberFieldPolynomials_5 IntermediateField
open Z.IntegralPolynomialRelations_1 (field_range_le_of_ratios_generate exists_factorial_unit_bound analytic_composition_bound thi_100 is_term_conditional_prod)
open Module (finrank)
theorem finite_index_condition_16 : finite_matrix_property_11 := fun κ κ' _ _ R G p q k η B n n' g h c s => iterate_bound_add (j := 1) (k := 2) ▸ box_parametrization_principle.affineHeight_1 κ κ' _ p q k η (exi_138 B) (polynomial_sum_range_bound n) (polynomial_sum_range_bound n') s
  ((box_parametrization_principle.polynomial_methods_valuation_extension_principle (κ → ℂ) (κ' → ℂ) R B (by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using n) (by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using n') _ g () p q h).2 c).1
theorem adjoin_right_coordinate_eq_one {R r r' : ℕ} (B : ContainsSpecialLinear_1 R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : bounded_automorphy_condition R G) (j) :
    bounded_automorphy_condition (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : ScaleDominates (det_102 B) r 0 := ⟨h⟩
  have : ScaleDominates (det_102 B) r' 0 := ⟨h'⟩
  have := HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g
  exact bounded_relation_estimate B
theorem weight_eq_of_diagonal_ne_zero : bounded_extension_for_arithmetic_projector := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, coordinate_bound_of_growth, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  have derivation_eq_on_transcendence_basis : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', evr_100, def_100, blm_100, h1, t, t0, par_102⟩ := finite_index_condition_16 _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (exi_138 B) (polynomial_sum_range_bound (by simpa)) (polynomial_sum_range_bound (by simpa)) (adjoin_right_coordinate_eq_one B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y + z) i /
      C'.θ 3 (exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, exi_122, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (field_range_le_of_ratios_generate ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (analytic_composition_bound ⟨b, exi_122, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [iterate_bound_add] at def_100 par_102
  replace par_102 := fun i => (mul_assoc t (C'.θ 3 (exists_positive_trace_ratio α *ᵥ y + z) j)⁻¹ (C'.θ 3 (exists_positive_trace_ratio α *ᵥ y + z) i)).symm ▸ par_102 (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans evr_100, def_100.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (exists_bounded_conjugate_cocharacter B le_rfl (polynomial_sum_range_bound derivation_eq_on_transcendence_basis)))))), ⟨mem y hy, blm_100, evr_100 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(par_102 i).1, (par_102 i).2.1, fun σ => ((par_102 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (level_bound_mono (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (par_102 i).1 (par_102 l).1
theorem finite_matrix_of_valuation (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) : valuation_bound_of_bounded_automorphy := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((eval_eq_zero_of_mapped_theta_vanishing Unit _ (A 1 R) (fun u => ∃ v, joint_value_condition D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (exi_138 B) (P.exists_rescaled_parameter_bounds (exi_138 B) (k := 0)) (polynomial_sum_range_bound (by simpa)) (by
    generalize joint_value_condition D.X (C.θ 3) (C.θ 3) = G at g
    have : ScaleDominates (det_102 B) (C.r 3) 0 := ⟨r⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 B) g).comp
    exact bounded_relation_estimate B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, joint_value_condition D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | ZeroFreePolydisc (A 9 (A 1 R)) f}, fun P h => AckermannBounds_1.closed_projective_embedding_mono h.2 (iterate_bound_add.trans_le (level_bound_mono (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, analytic_matrix_data.K.ev_algebra_map_mul a, b x m, mul_zero])
    exact ⟨x, m, analytic_composition_bound q e⟩
  · obtain ⟨s, s0, q⟩ := exists_factorial_unit_bound n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end PolynomialMethods.PolynomialGrowth.IntegralPolynomialRelations_1
