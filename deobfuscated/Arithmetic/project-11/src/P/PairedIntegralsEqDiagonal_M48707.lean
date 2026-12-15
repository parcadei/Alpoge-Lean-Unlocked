module

public import P.LocalizedIndicatorWeightSubEq_M73221
import P.FinsetSumCharacterCongr_M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearIndependence_1
theorem elimination_data_of_generators {B : FilteredNilpotentGenerators} {x : W.M.F} (hx : B.power_series_evaluation_condition x) : MetricCone.HomogeneousEliminationData (B.exi_106 W) (B.top W) x :=
  MetricCone.HomogeneousEliminationData.symm ((B.adj_100.filtration_split_iff x).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hx))

omit [W.IsDense] in
theorem low_term_cancel (B : FilteredNilpotentGenerators) : B.exi_106 W ⊞₂ B.top W = 0 := (binary_sum_comm _ _).trans B.adj_100

theorem translate_generator_condition {B : FilteredNilpotentGenerators} {x x' : W.M.F} (hx : B.power_series_evaluation_condition x) (hx' : B.power_series_evaluation_condition x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.exi_106 W) ⊞₂ (x ⊞₂ B.exi_106 W) = B.exi_106 W := by
  have adj_100 := low_term_cancel (W := W) B
  rw [← HomogeneousEliminationData.indep_pair_reassoc adj_100 (HomogeneousEliminationData.box adj_100 (elimination_data_of_generators hx') (elimination_data_of_sum_eq_zero adj_100)) (elimination_data_of_generators hx), binary_sum_comm _ x,
    ← HomogeneousEliminationData.indep_pair_reassoc adj_100 (elimination_data_of_generators hx) (elimination_data_of_generators hx'), e, B.adj_100, zero_box_add_1]

variable (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) (g : fib_100 p j) (i : ℕ)
include h hG

theorem lifting_coefficient_criterion : ∀ᶠ n in atTop, Mri_100.weighted_witt_matrix_condition ((fiber_nilpotent_generators_1 even_embedding g i).top W) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) (lifting_coefficient_condition G n) := by
  filter_upwards [fiber_reduction_erase h hG g i] with n hn
  have adj_100 := (fiber_nilpotent_generators_1 even_embedding g i).adj_100 (W := W)
  rw [hn, adj_100.filtration_split_iff]
  exact HomogeneousEliminationData.box adj_100 (elimination_data_of_generators (power_series_condition_of_bounded (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)).2)).symm
    ((adj_100.filtration_split_iff _).1 (FilteredNilpotentGenerators.local_affine_relation (uniform_criterion_erase h hG g i _)))

theorem lifting_bilinear_form_eq : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = -(j * det_scaled_evaluations_eq_smul η) ∧
    ∀ x, (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition x → matrix_family_bilinear_form (lifting_coefficient_condition G n) (x ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = matrix_family_bilinear_form (lifting_coefficient_condition G n) x - j * det_scaled_evaluations_eq_smul η := by
  filter_upwards [lifting_coefficient_criterion h hG g i, linear_coefficient_weight_eq_mul h hG (reduce_fiber_coordinate_ne_zero g i)] with n hn e
  have par := ((fiber_nilpotent_generators_1 even_embedding g i).adj_100.filtration_split_iff _).1 hn
  have e' : matrix_family_bilinear_form (lifting_coefficient_condition G n) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = -(j * det_scaled_evaluations_eq_smul η) := by
    rw [(even_embedding_coordinate_form g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_generators hx) (MetricCone.HomogeneousEliminationData.symm par), e', sub_eq_add_neg]⟩

theorem even_coordinate_vanishes : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = 0 :=
  (projective_reduction_pairing_bound h hG g i).2.mono fun _ hn => by rw [← residue_set_bot h hG, (hn _ bot_le).1]

theorem even_coordinate_top_eq : reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) = (fiber_nilpotent_generators_1 even_embedding g i).top W := by
  rw [(even_embedding_coordinate_form g i).top, hG.measure_decomposition h (siegel_uniformization_even g i)]

theorem odd_coordinate_eq_neg_mul : matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) =
    -(j * det_scaled_evaluations_eq_smul η) := by
  have par := elimination_data_of_generators (power_series_condition_of_bounded (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)).2)
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_generators (power_series_condition_of_bounded (even_form_mem h hG (reduce_fiber_coordinate_ne_zero g i)).2)) par, matrix_family_pairing_comm,
    (hG.exists_compatible_cone_pencil h (siegel_uniformization_even g i)).2.1]
  rw [MetricCone.HomogeneousEliminationData, (even_embedding_coordinate_form g i).top, matrix_family_pairing_comm _ (witt_lift_matrix_condition W _),
    (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ (siegel_uniformization_even g i)] at par
  linarith
end PrimeLinearIndependence_1

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
open PrimeLinearIndependence_1
include h hG

theorem top_valuation_decomposition (g : fib_100 p j) (i : ℕ) : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).top W) =
    (O.G' (exists_fraction_of_adjoin_eq g i) ⊞₂ O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i))) ⊞₂ O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  have ha := reduce_fiber_coordinate_ne_zero g i
  rw [← O.exponential_bound_of_coefficient_estimate h hG ha, ← even_coordinate_top_eq h hG]
  refine (O.T.transfer_dist_and_add_of_eventually_additive ?_).2
  filter_upwards [linear_coefficient_weight_eq_mul h hG ha, linear_coeff_reduction_succ h hG ha, even_coordinate_vanishes h hG g i] with n e₁ e₂ e₃
  rw [even_coordinate_top_eq h hG, (even_embedding_coordinate_form g i).top, e₁, e₂, e₃, add_zero]

theorem transform_fraction_coordinate (g : fib_100 p j) (i : ℕ) : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) =
    O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) ⊞₂ O.transfer_invariant_valuation_predicate (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) := by
  have ha := reduce_fiber_coordinate_ne_zero g i
  have hf := power_series_condition_of_bounded (even_coordinate_reduction_bounded h hG ha).2
  have hC := power_series_condition_of_bounded (even_form_mem h hG ha).2
  have e := translate_generator_condition hf hC (even_coordinate_top_eq h hG g i)
  refine (congrArg _ e.symm).trans (O.T.transfer_dist_and_add_of_eventually_additive ?_).2
  filter_upwards [lifting_bilinear_form_eq h hG g i, linear_coeff_reduction_succ h hG ha, even_coordinate_vanishes h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem even_coordinate_eq_fiber_sum (i : ℕ) : O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.fiber_coordinate 1 i := by
  have ha := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) i
  have hf := even_coordinate_reduction_bounded h hG ha
  have hC := even_form_mem h hG ha
  obtain ⟨-, hN, hon, -⟩ := power_series_map_of_derivations ⟨hf.1, power_series_condition_of_bounded hf.2⟩ ⟨hC.1, power_series_condition_of_bounded hC.2⟩ (even_coordinate_top_eq h hG 1 i)
  have h_loc_16674 := odd_coordinate_eq_neg_mul h hG 1 i
  have polynomial_eval_at_point : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) =
      -(j * det_scaled_evaluations_eq_smul η) := by
    filter_upwards [lifting_bilinear_form_eq h hG 1 i, even_coordinate_vanishes h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (power_series_condition_of_bounded hC.2), e₂, zero_sub]
  have scaled_pairing_coeff_square_bound : chart_measure_element D η l G (Finsupp.lapply i) =
      G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) := chart_measure_even_embedding h hG i
  generalize val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W = v at *
  obtain ⟨iso, add⟩ := O.T.transfer_dist_and_add_of_eventually_additive (u := G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i))) (u' := v) (by
    filter_upwards [eventually_bilinear_form_eq_zero h hG (coordinate_projection_condition_2 i), linear_coeff_up_succ h hG ha, polynomial_eval_at_point] with n e₁ e₂ e₃
    rw [← scaled_pairing_coeff_square_bound, e₁, e₂, e₃, add_neg_cancel])
  have adj_100 := O.compatible_pair_of_fiber h hG 1 i
  have h₁ : matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate v) (O.G' (exists_fraction_of_adjoin_eq 1 i)) = -(j * det_scaled_evaluations_eq_smul η) := by
    rw [matrix_family_pairing_comm, matrix_family_bilinear_form, O.transfer_preserves_size, O.transfer_preserves_size, iso]
    exact h_loc_16674
  have h₂ : j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate v) (O.fiber_coordinate 1 i) := O.fiber_coordinate_pairing h hG 1 i (polynomial_eval_at_point.mono fun n hn => by
    rw [hn, matrix_family_pairing_comm, bilinear_form_eq_zero_of_polar_1 hN hon (uniform_criterion_erase h hG 1 i _), zero_sub, neg_neg])
  have par : MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq 1 i)) (O.fiber_coordinate 1 i) (O.transfer_invariant_valuation_predicate v) := le_antisymm (adj_100.bilinear_le_adjoint_transform _) (by linarith)
  rw [O.functional_eq_transfer _ (coordinate_projection_condition_2 i), scaled_pairing_coeff_square_bound, add, binary_sum_comm _ (O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit v)]
  exact (HomogeneousEliminationData.presentation_support_restriction adj_100 par).symm

include hγ
theorem pairing_singleton_eq_integral (i i' : ℕ) :
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) i
  have hd : (Finsupp.single i' 1 : finite_coordinate_space p) ≠ 0 := by simp
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  have ske_100 := (projective_reduction_pairing_bound h hG 1 i).2
  have upper_half_plane_twist : matrix_family_bilinear_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [is_algebraic_of_polynomial_relation, reduce_lie_equation]
    split_ifs with e
    · simp [e, O.Z.bilinear_form_eq_integral_mul hγ one hd]
    · exact O.Z.bilinear_eq_zero_of_linear_independent hγ one (linear_independent_single_pair (Ne.symm e))
  have scaled_pairing_coeff_square_bound : matrix_family_bilinear_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.theta_pairing_eq_ite hγ one (coordinate_projection_condition_2 i) (by simp [e])]
      simp
    · rw [O.Z.pairing_zero_of_chart_vanishes hγ one (coordinate_projection_condition_2 i) hd (by simp [e]), neg_zero]
  have h_loc_16674 := ((O.image_condition_of_nonzero_reduction h hG ha).frame_vanishing_and_independence hγ).1 _ hd
  have h_loc_9381 := (O.weighted_matrix_condition_and_pairing_zero h hG hγ 1 i hd).2
  have period_field_value := O.matrix_pairing_nonneg h hG hγ (power_series_condition_of_bounded (even_form_mem h hG ha).2) (ske_100.mono fun _ hn AnalyticParametrization hB => (hn AnalyticParametrization hB).1) hd
  have pf := O.matrix_pairing_nonneg h hG hγ ((box_cone_and_is_closed _).1.box _ (power_series_condition_of_bounded (even_coordinate_reduction_bounded h hG ha).2) _ (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2)
    (ske_100.mono fun _ hn AnalyticParametrization hB => (hn AnalyticParametrization hB).2) hd
  have le := (O.T.weighted_matrix_condition_transfer_2 (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).adj_100 (lifting_coefficient_criterion h hG 1 i)).1.bilinear_le_adjoint_transform (O.Z.F γ (Finsupp.single i' 1))
  have top := O.top_valuation_decomposition h hG 1 i
  have neg := O.transform_fraction_coordinate h hG 1 i
  rw [O.even_coordinate_eq_fiber_sum h hG] at neg
  rw [matrix_family_pairing_comm] at h_loc_16674 h_loc_9381
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := pairing_box_add_of_opposite z (O.G' (exists_fraction_of_adjoin_eq 1 i)) (O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i)))
  have t₂ := (pairing_box_add_of_opposite z _ _).trans_eq (congrArg (matrix_family_bilinear_form z) top.symm)
  have n₁ := pairing_box_add_of_opposite z (O.Z.H 1 (Finsupp.lapply i)) (O.fiber_coordinate 1 i)
  have n₂ := (pairing_box_add_of_opposite z _ _).trans_eq (congrArg (matrix_family_bilinear_form z) neg.symm)
  rw [matrix_family_pairing_comm _ z, matrix_family_pairing_comm _ z]
  constructor <;> linarith

theorem paired_integrals_eq_diagonal (g : fib_100 p j) (i i' : ℕ) :
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).top W)) (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W)) (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have eval_sum_elim_eq_algebra_map_mul : fiber_nilpotent_generators_1 even_embedding g i = (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).move (lie_representation_of_adjoint_generation _ even_embedding g) := by simp [fiber_nilpotent_generators_1, FilteredNilpotentGenerators.move]
  obtain ⟨top, neg⟩ := FilteredNilpotentGenerators.moved_locus_eq_smul (W := W) (lie_representation_of_adjoint_generation _ even_embedding g) (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i)
  have act := O.map_step_move h hG hγ g (reduce_fiber_coordinate_ne_zero 1 i')
  rw [is_algebraic_of_polynomial_relation, reduce_lie_equation] at act
  rw [eval_sum_elim_eq_algebra_map_mul, top, neg, ← fiber_action_eq_lie_smul, ← fiber_action_eq_lie_smul, transfer_invariant_valuation_predicate, transfer_invariant_valuation_predicate, ← O.T.smul_transfer_eq_transfer_smul, ← O.T.smul_transfer_eq_transfer_smul, ← act, map_preserves_bilinear_form, map_preserves_bilinear_form]
  exact O.pairing_singleton_eq_integral h hG hγ i i'
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis
