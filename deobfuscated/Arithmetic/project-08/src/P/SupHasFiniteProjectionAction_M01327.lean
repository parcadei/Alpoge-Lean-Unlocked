module

public import P.Local_M53721
import P.CompactChartDensityGluing_M00191
import P.WeightedValueEqProjection_M05780
import P.ExistsGroupFactorization_M00243
import P.PlaneInterpolationBound_M69555
import P.SquareCornerBounds_M24769

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace Full_1

private theorem projection_coloring_sup_finite (Z : Full_1) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (β β' : ℝ) :
    Z.J (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') = ((Z.F x).represents_ultralimit_scalar_action β ⊔ (Z.F x').represents_ultralimit_scalar_action β').mul_volume_ball_le_lintegral_of_circle_average := by
  have units : integer_matrix_condition_4 (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β').v := (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β').2
  rw [← Z.rep.deg _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'), theta_functional_eq, weighted_value_eq_projection Z.rep.mass units]
  refine congrArg _ (Mri_100.ext (funext fun b => ?_))
  rw [weighted_filtration_shift, integral_matrix_block_compatibility, int_102.Sub.gradient_estimate_sup]
  exact congrArg₂ _ (int_102.Sub.gradient_one_eq_self _) (int_102.Sub.gradient_one_eq_self _)

namespace Local_1
variable {Z : Full_1} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ)
include hℓ

private theorem curve_condition_of_eventual_residue {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : D.prime_measure_data_1.curve_subobject_condition (Z.F x) (D.R.U x) := by
  simpa only [PureSubobjectMap.curve_subobject_condition, D.step_bound_eq_pairing x _ hx] using
    D.R.local_pairing_abs_bound eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) hx

private theorem sup_has_finite_projection_action {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (β β' : ℝ) :
    D.R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (D.R.U x) ⊔ D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (D.R.U x')) =
      ((Z.F x).represents_ultralimit_scalar_action β ⊔ (Z.F x').represents_ultralimit_scalar_action β').mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← Z.projection_coloring_sup_finite hx hx', Z.model.exists_bihomogeneous_coordinates.translate_difference_eq hx hx', ← Z.dyadic_valuation_eq hℓ D.R hx hx',
    ← (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates.translate_difference_eq hx hx', ← D.R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'), int_102.Sub.gradient_estimate_sup]
  exact congrArg _ (congrArg₂ _ (int_102.Sub.gradient_one_eq_self _).symm (int_102.Sub.gradient_one_eq_self _).symm)

private theorem configuration_filtration_sup {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (b b' t : ℝ) :
    D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.configuration_filtration_piece x b t ⊔ D.R.configuration_filtration_piece x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : configuration_space prime_measure_index}, y.EventualResidueModel → (y.eval_weighted_homogeneous_scale (Real.exp t)).EventualResidueModel := fun hy => eventual_residue_model_closure.scale hy pos
  have step : ∀ {y : configuration_space prime_measure_index}, y.EventualResidueModel → ∀ a,
      ((Z.F (y.eval_weighted_homogeneous_scale (Real.exp t))).represents_ultralimit_scalar_action (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.eval_weighted_homogeneous_scale (Real.exp t)) = _ := Z.rep.weighted_scale_eval eventual_residue_model_closure Z.model hy ne
    rw [Mri_100.shift_step, scale, Mri_100.smul_step_bounds ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.curve_condition_of_eventual_residue hℓ (plus hx)).represents_ultralimit_scalar_action (-(Real.exp t * b))).curve_join_bound Z.rep.mass
    ((D.curve_condition_of_eventual_residue hℓ (plus hx')).represents_ultralimit_scalar_action (-(Real.exp t * b'))) (D.sup_has_finite_projection_action hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem filtration_factorization {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (b φ : ℝ) :
    D.R.T.toRelativeSubmoduleMeasure.SquareCornerBounds atTop (D.R.configuration_filtration_piece x b) fun _ => D.R.T.exists_group_factorization φ (D.R.difference_eq_sum_self_pairings x b) := by
  refine (Closed_1.relative_measure_tendsto_zero (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.iterate_mem_ratio_closure _ _ (D.R.mem _ ?_)))
    (D.R.antitone_configuration_filtration eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ eventual_residue_model_closure.zero
  · exact eventual_residue_model_closure.scale hx (Real.exp_pos t)

theorem step_bound_le_sup {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (b b' : ℝ) :
    D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b) ⊔ D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.prime_measure_data_1.disjoint_average_norm_dist_bounds S ∈ D.R.T.C Unit := fun S => (D.prime_measure_data_1.pure S).1.1
  refine le_antisymm (Closed_1.le_of_forall_le_sup (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.mono.le_map_sup _ _)
  rw [D.step_bound_eq_pairing x b hx, D.step_bound_eq_pairing x' b' hx', Closed_1.exists_group_factorization, sup_sup_distrib_right]
  exact D.R.T.toCompleteStrictRank.dir_103 (((D.filtration_factorization hℓ hx b φ).ana_100 (D.filtration_factorization hℓ hx' b' φ)).mono
    (.of_forall (D.configuration_filtration_sup hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem specialized_block_unit_condition {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ) (h : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => D.R.difference_eq_sum_self_pairings (c.pow (x i)) (a i)) =
      D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => D.R.difference_eq_sum_self_pairings (configuration_space.combine_configurations (List.ofFn (x i))) (a i)) := by
  have key := D.R.local_ideal_uniform_estimate eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R)
    (infinite_place_bounds_1 := {y : Fin m → configuration_space prime_measure_index // ∀ j, (y j).FiniteLeftContinuousFiltration (c.I j)}) (fun y => configuration_space.combine_configurations (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.eventual_residue_models_of_filtrations y.2).2) (fun y => (c.eventual_residue_models_of_filtrations y.2).1)
    ⟨⟨fun _ => configuration_space.exists_bounded_local_ideal_expansion, fun _ => configuration_space.empty_configuration_filtration⟩, c.configuration_map_basepoint.2, c.configuration_map_basepoint.1⟩ 1 one_pos
    (fun v y ξ β hξ wed_100 => by
      simpa only [one_mul, (c.pow_eq_combined_weight (hξ _) _).1, (c.pow_eq_combined_weight (hξ _) _).2] using
        Z.prime_matrix_condition_21 ℓ hℓ c v (fun i j => ((y i).1 j).eval_weighted_homogeneous_scale (ξ i)) β wed_100 fun i j => ((y i).2 j).eval_weighted_homogeneous_scale (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end Local_1
end Full_1

end Ari_102
