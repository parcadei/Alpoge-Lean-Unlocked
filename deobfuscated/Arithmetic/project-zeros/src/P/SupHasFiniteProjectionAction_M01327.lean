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
  have wed_100 : integer_matrix_condition_4 (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β').v := fun _ => ⟨false, fun _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds]⟩
  rw [← Z.rep.deg _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'), theta_functional_eq, jacobian_shift_eq_zero_offset Z.rep.mass wed_100,
    weighted_value_eq_projection Z.rep.mass wed_100]
  congr 1 with b
  simp [weighted_filtration_shift, matrix_subspace, iSup_bool_eq, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, int_102.Sub.gradient_one_eq_self, sup_comm]

namespace Local_1
variable {Z : Full_1} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ)
include hℓ

private theorem curve_condition_of_eventual_residue {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : D.prime_measure_data_1.curve_subobject_condition (Z.F x) (D.R.U x) := by
  simpa only [PureSubobjectMap.curve_subobject_condition, D.step_bound_eq_pairing x _ hx] using
    D.R.local_pairing_abs_bound eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) hx

private theorem sup_has_finite_projection_action {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (β β' : ℝ) :
    D.R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (D.R.U x) ⊔ D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (D.R.U x')) =
      ((Z.F x).represents_ultralimit_scalar_action β ⊔ (Z.F x').represents_ultralimit_scalar_action β').mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← projection_coloring_sup_finite Z hx hx', Z.model.combine_projector_height_bounds.exists_bihomogeneous_coordinates.translate_difference_eq hx hx', ← Z.dyadic_valuation_eq hℓ D.R hx hx',
    ← (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates.translate_difference_eq hx hx', ← D.R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'),
    int_102.Sub.gradient_estimate_sup]
  simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, int_102.Sub.gradient_one_eq_self]

private theorem configuration_filtration_sup {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (b b' t : ℝ) :
    D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.configuration_filtration_piece x b t ⊔ D.R.configuration_filtration_piece x' b' t := by
  obtain ⟨ξ, h_ne_zero_246⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, h_ne_zero_246]
    positivity
  have step_eq : ∀ {z : configuration_space prime_measure_index}, z.EventualResidueModel → ∀ c,
      (Z.F (z.eval_weighted_homogeneous_scale (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← h_ne_zero_246, Z.rep.weighted_scale_eval eventual_residue_model_closure Z.model hz hξ, Mri_100.smul_step_bounds hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := eventual_residue_model_closure.scale hx (Real.exp_pos t)
  have hX' := eventual_residue_model_closure.scale hx' (Real.exp_pos t)
  have h := ((curve_condition_of_eventual_residue hℓ D hX).represents_ultralimit_scalar_action (-(Real.exp t * b))).curve_join_bound Z.rep.mass
    ((curve_condition_of_eventual_residue hℓ D hX').represents_ultralimit_scalar_action (-(Real.exp t * b'))) (sup_has_finite_projection_action hℓ D hX hX' _ _).ge
  simp only [Mri_100.shift_step, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem filtration_factorization {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (b φ : ℝ) :
    D.R.T.toRelativeSubmoduleMeasure.SquareCornerBounds atTop (D.R.configuration_filtration_piece x b) fun _ => D.R.T.exists_group_factorization φ (D.R.difference_eq_sum_self_pairings x b) := by
  exact (Closed_1.relative_measure_tendsto_zero (fun t => (D.R.T.C Unit).inf_mem
      (Closed_1.pow_unit_1 D.R.T.o ▸ Closed_1.origin_mem_unit_cone_1)
      (D.R.T.iterate_mem_ratio_closure _ _ (D.R.mem _ (eventual_residue_model_closure.scale hx (Real.exp_pos t)))))
    (D.R.antitone_configuration_filtration eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates
    (Z.residue_model_of_closed_configuration hℓ D.R) hx b)).2 φ

theorem step_bound_le_sup {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) (b b' : ℝ) :
    D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b) ⊔ D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone.le_map_sup _ _)
  rw [D.step_bound_eq_pairing x b hx, D.step_bound_eq_pairing x' b' hx']
  have h_mem_2089 : ∀ {z : configuration_space prime_measure_index}, z.EventualResidueModel → ∀ c, D.R.difference_eq_sum_self_pairings z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.principal_part_basis_and_rank eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) hz c).1.1
  refine Closed_1.le_of_forall_le_sup (D.prime_measure_data_1.pure _).1.1 ((D.R.T.C Unit).sup_mem (h_mem_2089 hx b) (h_mem_2089 hx' b'))
    fun φ => CompleteStrictRank.dir_103 D.R.T.toCompleteStrictRank (l := atTop)
      (((filtration_factorization hℓ D hx b φ).ana_100 (filtration_factorization hℓ D hx' b' φ)).mono
    (.of_forall (configuration_filtration_sup hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem specialized_block_unit_condition {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ) (h : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => D.R.difference_eq_sum_self_pairings (c.pow (x i)) (a i)) =
      D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => D.R.difference_eq_sum_self_pairings (configuration_space.combine_configurations (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → configuration_space prime_measure_index :=
      fun o => o.elim configuration_space.exists_bounded_local_ideal_expansion fun i => configuration_space.combine_configurations (List.ofFn (x i))
  let x₁ : Option κ → configuration_space prime_measure_index := fun o => o.elim configuration_space.exists_bounded_local_ideal_expansion fun i => c.pow (x i)
  have key := D.R.local_ideal_uniform_estimate eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates
    (Z.residue_model_of_closed_configuration hℓ D.R) x₀ x₁ (fun o => o.rec eventual_residue_model_closure.zero fun i => (c.eventual_residue_models_of_filtrations (h i)).2)
    (fun o => o.rec eventual_residue_model_closure.zero fun i => (c.eventual_residue_models_of_filtrations (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → configuration_space prime_measure_index := fun i j => ((a' i).elim configuration_space.exists_bounded_local_ideal_expansion fun k => x k j).eval_weighted_homogeneous_scale (ξ i)
  have hy : ∀ i j, (y i j).FiniteLeftContinuousFiltration (c.I j) := fun i j => by
    refine .eval_weighted_homogeneous_scale ?_ (hξ i)
    cases a' i
    exacts [configuration_space.empty_configuration_filtration, h _ j]
  have e : ∀ i, (x₁ (a' i)).eval_weighted_homogeneous_scale (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).eval_weighted_homogeneous_scale (ξ i) = configuration_space.combine_configurations (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, configuration_space.eval_weighted_scale_eq_self (hξ i), c.configuration_map_basepoint, c.pow_eq_combined_weight (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.prime_matrix_condition_21 ℓ hℓ c v' y β hv' hy
end Local_1
end Full_1

end Ari_102
