module

public import P.LocalizedIndicatorWeightSubEq_M71742

import P.FinsetSumCharacterCongr_M31861

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (move moved_locus_eq_smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearIndependence_1

theorem elimination_data_of_generators {B : FilteredNilpotentGenerators} {x : W.M.F} (hx : B.power_series_evaluation_condition x) : MetricCone.HomogeneousEliminationData (B.exi_106 W) (B.top W) x := by
  exact ((FilteredNilpotentGenerators.adj_100 B).weighted_condition_iff_elimination.mp (FilteredNilpotentGenerators.weighted_condition_of_power_series hx)).symm

omit [W.IsDense] in
theorem low_term_cancel (B : FilteredNilpotentGenerators) : B.exi_106 W ⊞₂ B.top W = 0 := by
  exact (FilteredNilpotentGenerators.adj_100 (W := W) B).symm

theorem translate_generator_condition {B : FilteredNilpotentGenerators} {x x' : W.M.F} (hx : B.power_series_evaluation_condition x) (hx' : B.power_series_evaluation_condition x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.exi_106 W) ⊞₂ (x ⊞₂ B.exi_106 W) = B.exi_106 W := by
  have h0 := low_term_cancel (W := W) B
  have ha := HomogeneousEliminationData.box h0 (elimination_data_of_generators hx') (elimination_data_of_generators (FilteredNilpotentGenerators.power_series_evaluation_conditions B).2)
  rw [← HomogeneousEliminationData.indep_pair_reassoc h0 ha (elimination_data_of_generators hx), binary_sum_comm (x' ⊞₂ B.exi_106 W) x,
    ← HomogeneousEliminationData.indep_pair_reassoc h0 (elimination_data_of_generators hx) (elimination_data_of_generators hx'), e, binary_sum_comm (B.top W), h0, zero_box_add_1]

variable (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) (g : fib_100 p j) (i : ℕ)

include h hG

theorem lifting_coefficient_criterion :
    ∀ᶠ n in atTop, Mri_100.weighted_witt_matrix_condition ((fiber_nilpotent_generators_1 even_embedding g i).top W) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) (lifting_coefficient_condition G n) := by
  filter_upwards [fiber_reduction_erase h hG g i] with n hn
  have o := FilteredNilpotentGenerators.adj_100 (W := W) (fiber_nilpotent_generators_1 even_embedding g i)
  rw [hn, o.weighted_condition_iff_elimination]
  exact HomogeneousEliminationData.box o (o.weighted_condition_iff_elimination.mp (FilteredNilpotentGenerators.weighted_condition_of_power_series (power_series_condition_of_bounded (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)).2)))
    (o.weighted_condition_iff_elimination.mp (FilteredNilpotentGenerators.local_affine_relation (uniform_criterion_erase h hG g i _)))

theorem lifting_bilinear_form_eq : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = -(j * det_scaled_evaluations_eq_smul η) ∧
    ∀ x, (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition x →
      matrix_family_bilinear_form (lifting_coefficient_condition G n) (x ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = matrix_family_bilinear_form (lifting_coefficient_condition G n) x - j * det_scaled_evaluations_eq_smul η := by
  filter_upwards [lifting_coefficient_criterion h hG g i, linear_coefficient_weight_eq_mul h hG (reduce_fiber_coordinate_ne_zero g i)] with n hk hF
  have hp : MetricCone.HomogeneousEliminationData ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) ((fiber_nilpotent_generators_1 even_embedding g i).top W) (lifting_coefficient_condition G n) :=
    ((FilteredNilpotentGenerators.adj_100 _).weighted_condition_iff_elimination.mp hk).symm
  have hn : matrix_family_bilinear_form (lifting_coefficient_condition G n) ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = -(j * det_scaled_evaluations_eq_smul η) := by
    have := hp; rw [MetricCone.HomogeneousEliminationData, (even_embedding_coordinate_form g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_generators hx) hp, hn]; ring⟩

theorem even_coordinate_vanishes : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) = 0 :=
  (projective_reduction_pairing_bound h hG g i).2.mono fun n hn => by rw [← residue_set_bot h hG]; exact (hn ⊥ bot_le).1

theorem even_coordinate_top_eq : reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) = (fiber_nilpotent_generators_1 even_embedding g i).top W := by
  rw [(even_embedding_coordinate_form g i).top]; exact Num_100.measure_decomposition h hG (siegel_uniformization_even g i)

theorem odd_coordinate_eq_neg_mul :
    matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) =
      -(j * det_scaled_evaluations_eq_smul η) := by
  have hu := siegel_uniformization_even (p := p) g i
  have hp := elimination_data_of_generators (power_series_condition_of_bounded (up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)).2)
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_generators (power_series_condition_of_bounded (even_form_mem h hG (reduce_fiber_coordinate_ne_zero g i)).2)) hp, matrix_family_pairing_comm,
    (Num_100.exists_compatible_cone_pencil h hG hu).2.1]
  have hm := (Num_100.lifted_filtration_properties h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [MetricCone.HomogeneousEliminationData, (even_embedding_coordinate_form g i).top, matrix_family_pairing_comm _ (witt_lift_matrix_condition W _)] at hp
  linarith

end PrimeLinearIndependence_1

namespace PrimeLinearModel

variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bounded_on_fundamental_interval p γ)

open PrimeLinearIndependence_1

include h hG

theorem top_valuation_decomposition (g : fib_100 p j) (i : ℕ) : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).top W) =
    (O.G' (exists_fraction_of_adjoin_eq g i) ⊞₂ O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i))) ⊞₂ O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  have hd := reduce_fiber_coordinate_ne_zero g i
  rw [← even_coordinate_top_eq h hG g i, ← exponential_bound_of_coefficient_estimate O h hG hd]
  refine (O.T.transfer_dist_and_add_of_eventually_additive ?_).2
  filter_upwards [linear_coefficient_weight_eq_mul h hG hd, linear_coeff_reduction_succ h hG hd, even_coordinate_vanishes h hG g i] with n a b c
  rw [even_coordinate_top_eq h hG g i, (even_embedding_coordinate_form g i).top, a, b, c]; ring

theorem transform_fraction_coordinate (g : fib_100 p j) (i : ℕ) : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) =
    O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) ⊞₂
      O.transfer_invariant_valuation_predicate (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) := by
  have hd := reduce_fiber_coordinate_ne_zero g i
  have hf := power_series_condition_of_bounded (even_coordinate_reduction_bounded h hG hd).2
  have hC := power_series_condition_of_bounded (even_form_mem h hG hd).2
  have e := translate_generator_condition hf hC (even_coordinate_top_eq h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.transfer_dist_and_add_of_eventually_additive ?_).2
  filter_upwards [lifting_bilinear_form_eq h hG g i, linear_coeff_reduction_succ h hG hd, even_coordinate_vanishes h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem even_coordinate_eq_fiber_sum (i : ℕ) : O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.fiber_coordinate 1 i := by
  have hd := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) i
  have hC := power_series_condition_of_bounded (even_form_mem h hG hd).2
  have adj_100 := O.compatible_pair_of_fiber h hG 1 i
  have hy := chart_measure_even_embedding h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂
      (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)) =
      matrix_family_bilinear_form (lifting_coefficient_condition G n) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i))) +
        matrix_family_bilinear_form (lifting_coefficient_condition G n) (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) := by
    filter_upwards [eventually_bilinear_form_eq_zero h hG (coordinate_projection_condition_2 i), linear_coeff_up_succ h hG hd, lifting_bilinear_form_eq h hG 1 i,
      even_coordinate_vanishes h hG 1 i] with n a b c e
    rw [is_algebraic_of_polynomial_relation, ← hy, a, ← is_algebraic_of_polynomial_relation, b, c.2 _ hC, e]; ring
  have k : Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq 1 i)) (O.fiber_coordinate 1 i)
      (O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)) := by
    have off := uniform_criterion_erase h hG 1 i
    have h₁ := O.bilinear_form_le_transfer_1 (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)
      (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)))
    rw [matrix_family_pairing_comm, odd_coordinate_eq_neg_mul h hG] at h₁
    have h₂ := O.fiber_coordinate_pairing h hG 1 i (r := j * det_scaled_evaluations_eq_smul η)
        (u := val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) <| by
      filter_upwards [lifting_bilinear_form_eq h hG 1 i, even_coordinate_vanishes h hG 1 i] with n a c
      have complex_coordinate_components := (FilteredNilpotentGenerators.adj_100 (W := W) (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i)).weighted_condition_iff_elimination.mp
        (FilteredNilpotentGenerators.local_affine_relation (off (Finset.range n)))
      rw [HomogeneousEliminationData.pairing_box_add_of_opposite (low_term_cancel _) (elimination_data_of_generators hC) complex_coordinate_components.symm, a.2 _ hC, c,
        matrix_family_pairing_comm, bilinear_form_eq_zero_of_polar_1 (even_form_mem h hG hd).1 hC (off _), matrix_family_pairing_comm,
        bilinear_form_eq_zero_of_polar_1 (FilteredNilpotentGenerators.preserved_under_nonneg_shift (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i)).2 (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2 (off _)]
      linarith
    rw [adj_100.filtration_split_iff]
    linarith [adj_100.bilinear_le_adjoint_transform (O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W))]
  rw [O.functional_eq_transfer _ (coordinate_projection_condition_2 i), hy, ← is_algebraic_of_polynomial_relation, (O.T.transfer_dist_and_add_of_eventually_additive add).2, binary_sum_comm (O.transfer_invariant_valuation_predicate _),
    adj_100.double_translate_eq_self k]

include hγ

theorem pairing_singleton_eq_integral (i i' : ℕ) :
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : finite_coordinate_space p) ≠ 0 := by simp
  have e₁ : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i) = Finsupp.single i 1 := by rw [is_algebraic_of_polynomial_relation, reduce_lie_equation]
  have hd := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) i
  have hC := power_series_condition_of_bounded (even_form_mem h hG hd).2
  have pairing_neg_left := (box_cone_and_is_closed (fiber_nilpotent_generators_1 even_embedding 1 i)).1.box _ (power_series_condition_of_bounded (even_coordinate_reduction_bounded h hG hd).2) _ (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2
  have h_loc_3277 := O.weighted_matrix_condition_and_pairing_zero h hG hγ 1 i hd'
  have period_function_space := ((O.compatible_pair_of_fiber h hG 1 i).filtration_split_iff _).1 h_loc_3277.1
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := (projective_reduction_pairing_bound h hG 1 i).2
  have period_field_value := O.matrix_pairing_nonneg h hG hγ hC (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.mono fun n hn AnalyticParametrization hB => (hn AnalyticParametrization hB).1) hd'
  have pf := O.matrix_pairing_nonneg h hG hγ pairing_neg_left (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.mono fun n hn AnalyticParametrization hB => (hn AnalyticParametrization hB).2) hd'
  have assemble_coefficient_data : matrix_family_bilinear_form (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.bilinear_form_eq_integral_mul (γ := 1) (γ' := γ) (measurable_bounded_on_fundamental_interval.const 1) hγ hd']; simp
    · exact O.Z.bilinear_eq_zero_of_linear_independent (γ := 1) (γ' := γ) (measurable_bounded_on_fundamental_interval.const 1) hγ (linear_independent_single_pair hi)
  have differentiability_condition_2 : matrix_family_bilinear_form (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.theta_pairing_eq_ite (γ := γ) (γ' := 1) hγ (measurable_bounded_on_fundamental_interval.const 1) (coordinate_projection_condition_2 i) (by simp)]; simp
    · rw [O.Z.pairing_zero_of_chart_vanishes (γ := γ) (γ' := 1) hγ (measurable_bounded_on_fundamental_interval.const 1) (coordinate_projection_condition_2 i) hd'
        (by simp [hi]), neg_zero]
  have adj_100 : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).top W) ⊞₂ O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W) =
      0 := by
    rw [← (O.T.transfer_dist_and_add_of_eventually_additive ?_).2, FilteredNilpotentGenerators.adj_100]
    · exact Fin_101.MeasurePreservingSubmoduleMap.adjoint_difference_zero _
    filter_upwards [lifting_bilinear_form_eq h hG 1 i, linear_coefficient_weight_eq_mul h hG hd] with n a b
    rw [FilteredNilpotentGenerators.adj_100, bilinear_form_zero_right, (even_embedding_coordinate_form 1 i).top, b, a.1]; ring
  have s := bilinear_add_nonpos_of_sum_zero adj_100 (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := pairing_box_add_of_opposite (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (exists_fraction_of_adjoin_eq 1 i) ⊞₂ O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i))) (O.transfer_invariant_valuation_predicate (val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq 1 i))))
  have t₂ := pairing_box_add_of_opposite (O.Z.F γ (Finsupp.single i' 1)) (O.G' (exists_fraction_of_adjoin_eq 1 i))
    (O.Z.F 1 (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i)))
  have n₁ := pairing_box_add_of_opposite (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.fiber_coordinate 1 i)
    (O.transfer_invariant_valuation_predicate (reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i)) ⊞₂ (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W))
  have n₂ := pairing_box_add_of_opposite (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.fiber_coordinate 1 i)
  rw [← top_valuation_decomposition O h hG, e₁] at t₁
  rw [e₁, matrix_family_pairing_comm (O.Z.F γ _) (O.Z.F 1 _), assemble_coefficient_data] at t₂
  rw [← even_coordinate_eq_fiber_sum O h hG, ← transform_fraction_coordinate O h hG] at n₁
  rw [differentiability_condition_2, ← even_coordinate_eq_fiber_sum O h hG] at n₂
  rw [matrix_family_pairing_comm] at h_loc_3277
  rw [matrix_family_pairing_comm (O.transfer_invariant_valuation_predicate _), matrix_family_pairing_comm (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W))]
  constructor <;> linarith [h_loc_3277.2]

theorem paired_integrals_eq_diagonal (g : fib_100 p j) (i i' : ℕ) :
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).top W)) (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W)) (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have h_cont_63 : fiber_nilpotent_generators_1 even_embedding g i = (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).move (lie_representation_of_adjoint_generation _ even_embedding g) := by
    simp only [fiber_nilpotent_generators_1, FilteredNilpotentGenerators.move, map_one, mul_one]
  have hd' : reduce_finsupp_mod_prime (lie_preservation_equations i' : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by rw [reduce_lie_equation]; simp
  have upper_half_plane_twist : O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i')) = O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← reduce_lie_equation, O.map_step_move h hG hγ g hd']
  have exists_unique_adic_variable_lift : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).top W) = O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).top W)) := by
    rw [O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, h_cont_63, (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1]
  have en : O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding g i).exi_106 W) = O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.transfer_invariant_valuation_predicate ((fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).exi_106 W)) := by
    rw [O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, h_cont_63, (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).2]
  rw [upper_half_plane_twist, exists_unique_adic_variable_lift, en, map_preserves_bilinear_form, map_preserves_bilinear_form]; exact O.pairing_singleton_eq_integral h hG hγ i i'

end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
