module

public import P.GrowthDualityHypothesesOfSizeBounds_M58958
public import P.EffectiveFormBombieriLangHeight_M86246
public import P.IdealConditionMono_M79022
public import P.ExistsLocalSectionRefinement_M25995
public import P.JacobianBoundMono_M27265
public import P.BoundedOfLift_M44441
public import P.DetMemSubfield_M78411
public import P.AlgebraicSizeMonoReindex_M16519
public import P.EffectiveFormBoundMono_M00185
public import P.TotalDegreeMapIntLe_M28387
public import P.GradedPolynomialConditionHolds_M57020
public import P.AddTwoLeWindow_M25119
public import P.PolynomialEquationConditionHolds_M84553
public import P.QuadraticGrowthIdealProperty_M01707
public import P.PrimrecPow_M47210
public import P.PeriodBoundOfLinearRelations_M93852
public import P.PrimrecPow_M75877
public import P.ExistsPositiveDivisorLevel_M32949

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

theorem dual_differentiation_matrix_bound : RankOneRootRelations.level_slope_condition (fun g => 4 * dual_ideal_norm_bound g) matrix_differential_bound := by
  intro g
  have hpos : 0 < dual_ideal_norm_bound g := by unfold dual_ideal_norm_bound matrix_degree_bound; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : dual_ideal_norm_bound g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact triangular_weight_differential_bound (finite_size_condition_of_four_dvd hM h4 hle) d F hF h

def genus_bound_4 (g : ℕ) : ℕ := ideal_index_bound g * (4 * dual_ideal_norm_bound g * (4 * dual_ideal_norm_bound (g + 1)))

def growth_envelope (g M : ℕ) : ℕ := degree_bound_sequence (RankOneRootRelations.height_slope_bound matrix_differential_bound) (g + M)

theorem computable_root_relation_set (size : ∀ G G', theta_locus_at 3 G G' → Pol_100.EquivariantRadialContraction G') (hn : Pol_100.integral_extension_transfer_at_theta_locus) :
    polynomial_bound_specification genus_bound_4 growth_envelope growth_envelope (fun g M _ => 2 * growth_envelope g M) ∧
      Computable (degree_bound_sequence (RankOneRootRelations.height_slope_bound matrix_differential_bound)) :=
  (growth_bound_of_bombieri_lang (growth_duality_hypotheses_of_size_bounds size hn w_arith.AnalyticHypotheses.effective_form_bombieri_lang_height) w_arith.AnalyticHypotheses.effective_form_bombieri_lang_height polynomial_factor_condition_holds_2 polynomial_family_condition_holds polynomial_derivation_rank pair_of_derivation_basis
    framed_cone_of_polynomial_bounds graded_polynomial_condition_holds to_pointed_family polynomial_equation_condition_holds exi_100 polynomial_degree_condition_63 ideal_index_bound _ _ exists_positive_divisor_level
    (RankOneRootRelations.polynomial_bound_of_level_slope dual_differentiation_matrix_bound)).imp_right
      fun h => h RankOneRootRelations.computable_matrix_bound_finset

theorem computable_genus_bound : Computable genus_bound_4 :=
  Primrec.nat_mul.to_comp.comp computable_ideal_index (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computable_dual_polynomial_differentiation)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_dual_polynomial_differentiation.comp Computable.succ)))

theorem polynomial_transform_of_integrality (size : ∀ G G', theta_locus_at 3 G G' → Pol_100.EquivariantRadialContraction G') (hn : Pol_100.integral_extension_transfer_at_theta_locus) :
    exists_computable_polynomial_bound_parameters := by
  obtain ⟨h, hc⟩ := computable_root_relation_set size hn
  have hb : Computable₂ growth_envelope := hc.comp Primrec.nat_add.to_comp
  exact ⟨genus_bound_4, growth_envelope, growth_envelope, fun g M _ => 2 * growth_envelope g M, computable_genus_bound,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem polynomial_property_constant_four : polynomial_threshold_condition ideal_index_bound := fun g hg =>
  ⟨by unfold ideal_index_bound; omega, fun M hM hdvd =>
    (matrix_and_independence_conditions g hg M hM
      ((by unfold ideal_index_bound; omega : dual_ideal_norm_bound g ≤ ideal_index_bound g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
