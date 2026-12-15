module

public import P.ExistsBaseCoordinatesOfGaloisStableLin_M33993

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis PrimeLocalAnalysis.PrimeIndexedMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l η' l' : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {u Φ : W.M.F}
include h hG
theorem TwoPointTestFunction.pair_cost_le_of_minimal (hΦ : TwoPointTestFunction O η' l' u Φ) : Φ ⊞₂ RationalSymplecticTransport η' l' • G.up (j + 1) (prime_power_residue_family p j 2) =
    lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2) • Φ ⊞₂ RationalSymplecticTransport η' l' • G.up (j + 1) (prime_power_residue_family p j 1) := by
  have K := (fiber_closed_box_cone h hG (1 : fib_100 p j)).1
  have mem := lift_mem_prime_fiber h hG O 1
  have product_coordinate_model_of_automorphic_norm := fun a => K.smul (RationalSymplecticTransport η' l') _ (mem a)
  have exists_polynomial_lower_bound := fun {x y : W.M.F} (hx : x ∈ local_model_submodule_2 G 1) (hy : y ∈ local_model_submodule_2 G 1) => fiber_map_dist_and_add h hG O.T hx hy
  have e₀ : exists_fraction_of_adjoin_eq (transform_function_pair p j 1 2) 0 = lie_preservation_equations 0 := swap_apply_generator 1 2 0
  have e₁ : exists_fraction_of_adjoin_eq (transform_function_pair p j 1 2) 1 = lie_preservation_equations 2 := swap_apply_generator 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (transform_function_pair p j 1 2)
  have hm' := reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (g' := 1) e₀ e₁) hm)
  have h_analytic_55 := reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq
  have h_loc_3277 := fun a => O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η' l') _ (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero a))
  have eventually_weighted_matrix_condition := fun a b =>
    O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η' l') _ (pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero a) (reduce_lie_equations_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := uniform_pair_iff.1
    (uniform_observable_of_uniform_pair.comp (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _)) : siegel_uniformization_1 (exi_114 (prime_power_residue_family p j 0) (relation_term_family p j 1 2)))
  have f := fun a => (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line (prime_power_residues_general_position a).eventually_norm_sub_fderiv_le_second_variable
  have complex_of_rooted_direction_system := fun {y y'} (hy : bou_100 (relation_term_family p j 1 2) y) (hy' : bou_100 (relation_term_family p j 1 2) y') =>
    (indep_dist_and_assoc ind ((equivariant_filtration_up_succ h hG).preserved_under_nonneg_shift _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (observable_relation_prime_power_zero_one _ (prime_power_residue_family p j 2))
  have f₂ := (f 2).mono (coordinate_pair_relation (prime_power_residue_family p j 1) _)
  have exi_200 : ∀ a b c, (O.G' (lie_preservation_equations a) ⊞₂ O.G' (lie_preservation_equations b)) ⊞₂ O.G' (lie_preservation_equations c) =
      O.transfer_invariant_valuation_predicate ((G.up (j + 1) (prime_power_residue_family p j a) ⊞₂ G.up (j + 1) (prime_power_residue_family p j b)) ⊞₂ G.up (j + 1) (prime_power_residue_family p j c)) :=
    fun a b c => ((exists_polynomial_lower_bound (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (exists_polynomial_lower_bound (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((exists_polynomial_lower_bound (K.box _ h_analytic_55 _ (product_coordinate_model_of_automorphic_norm 2)) (K.box _ hm' _ (product_coordinate_model_of_automorphic_norm 1))).1.symm.trans ?_)
  rw [(exists_polynomial_lower_bound h_analytic_55 (product_coordinate_model_of_automorphic_norm 2)).2.1, (exists_polynomial_lower_bound hm' (product_coordinate_model_of_automorphic_norm 1)).2.1, O.T.map_nnreal_smul_1, O.T.map_nnreal_smul_1, dist_eq_zero]
  change O.transfer_invariant_valuation_predicate _ ⊞₂ _ • O.G' (lie_preservation_equations 2) = O.transfer_invariant_valuation_predicate _ ⊞₂ _ • O.G' (lie_preservation_equations 1)
  rw [hΦ.transfer_invariant_valuation_predicate, hgr, e₀, e₁, prime_model_pair, prime_model_pair, add_frame_right_comm (measurable_bounded_interval_profile η' l') (eventually_weighted_matrix_condition 0 1) (h_loc_3277 2) (reduce_lie_equations_ne_zero 0),
    add_frame_right_comm (measurable_bounded_interval_profile η' l') (eventually_weighted_matrix_condition 0 2) (h_loc_3277 1) (reduce_lie_equations_ne_zero 0), ← smul_metric_cone_box, ← smul_metric_cone_box, exi_200, exi_200,
    ← complex_of_rooted_direction_system f₁ f₂, ← complex_of_rooted_direction_system f₂ f₁, binary_sum_comm (G.up _ (prime_power_residue_family p j 1))]
theorem TwoPointTestFunction.split (hΦ : TwoPointTestFunction O η' l' u Φ) :
    Φ = RationalSymplecticTransport η' l' • G.up (j + 1) (prime_power_residue_family p j 1) ⊞₂ filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ := by
  have h_le_391 := equivariant_filtration_smul_1 (equivariant_filtration_up_succ h hG) (RationalSymplecticTransport η' l')
  have hfix := hΦ.exists_base_coordinates_of_galois_stable_line h hG
  have σ₀ : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2)) (prime_power_residue_family p j 0) = prime_power_residue_family p j 0 :=
    (even_coordinate_form_equivariant _ _).trans (congrArg even_coordinate_form (swap_apply_generator 1 2 0))
  have σ₁ : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2)) (prime_power_residue_family p j 1) = prime_power_residue_family p j 2 :=
    (even_coordinate_form_equivariant _ _).trans (congrArg even_coordinate_form (swap_apply_generator 1 2 1))
  have h_loc_19603 : bou_100 (relation_term_family p j 0 2) (lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2) • Φ) := by
    rw [relation_term_family, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : bou_100 (prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ) := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1
  have keep := smul_bounded_filtration_map (lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2)) (prime_power_residue_family p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (filtration_level_condition_bounded_filtration_map (relation_term_family p j 0 1)) (hΦ.pair_cost_le_of_minimal h hG)
  rwa [binary_sum_comm, binary_sum_comm (_ • Φ),
    filtration_add_independent (uniform_pair_iff.1 uniform_observable_of_uniform_pair).2.2.symm (fun _ _ e => e)
      (h_le_391.preserved_under_nonneg_shift _ (prime_power_residues_general_position 2).eventually_norm_sub_fderiv_le_second_variable) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (prime_power_residues_general_position 2).eventually_norm_sub_fderiv_le_second_variable) hfix, filtration_level_condition_bounded_filtration_map,
    pro_108 ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) hfix,
    filtration_map_eq_of_mutual_observability (Z := relation_term_family p j 0 1) (Z' := relation_term_family p j 1 0) (observable_relation_comp_1 _ Prod.swap)
      (observable_relation_comp_1 _ Prod.swap),
    filtration_map_independent_sum (uniform_pair_iff.1 (uniformization_swap_trace uniform_observable_of_uniform_pair)).2.2 (observable_relation_prime_power_zero_one _ _)
      (h_le_391.preserved_under_nonneg_shift _ (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable) h_loc_19603, ← keep] at e
theorem TwoPointTestFunction.lift (hΦ : TwoPointTestFunction O η' l' u Φ) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') {a a' : ℝ → ℝ≥0}
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l') a a' u) :
    O.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') (transport_along_observable (prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η' l'
  have h_le_391 := equivariant_filtration_smul_1 (equivariant_filtration_up_succ h hG) (RationalSymplecticTransport η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  have f₀ : bou_100 (prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ) := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1
  obtain ⟨eqv, h_arg_11001⟩ := equivariant_extension_spec u₀ f₀
  set q₀ := filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ
  set q := transport_along_observable (prime_power_residue_family p j 0) q₀
  have n₀ : mem_polar_cone_1 q₀ := (mem_polar_cone_iff_pairing_eq_zero _).2 (by
    rw [← (indep_sum_polar_properties ind.symm (h_le_391.preserved_under_nonneg_shift _ u₁) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line u₁) f₀).1, ← split]
    exact (mem_polar_cone_iff_pairing_eq_zero _).1 hΦ.preserved_under_nonneg_shift)
  have equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing u₀ hL
    rw [← eqv g _ u₀, h_arg_11001]
    exact n₀.g g⟩
  have local_derivation_defect_le := O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero (p := p) (j := j) 0)
  have h_loc_2936 : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (q L) (G.up (j + 1) L) = RationalSymplecticTransport η' l' * (j * det_scaled_evaluations_eq_smul η) := fun L hL => by
    obtain ⟨g, rfl⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing u₀ hL
    rw [← eqv g _ u₀, ← (equivariant_filtration_up_succ h hG).eqv g _ u₀, bilinear_form_smul_invariant_1, h_arg_11001,
      ← bilinear_add_eq_right_of_indep ind.symm (h_le_391.preserved_under_nonneg_shift _ u₁) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line u₁) f₀ ((equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₀), ← split]
    refine (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (lift_mem_prime_fiber h hG O 1 0)).2.2.symm.trans ?_
    have adj_100 := O.Z.adj_100 hψ (coordinate_projection_condition_2 0) (d := reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (by simp [reduce_lie_equation])
    have eventually_weighted_matrix_condition := O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η' l') _
      (pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1))
    change matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate Φ) (O.G' (lie_preservation_equations 0)) = _
    rw [hΦ.transfer_invariant_valuation_predicate, prime_model_pair, matrix_family_pairing_comm, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (elimination_of_coord_ne_zero hψ eventually_weighted_matrix_condition (by simp [reduce_lie_equation]))
        (elimination_of_coord_ne_zero hψ local_derivation_defect_le (by simp [reduce_lie_equation])), (local_derivation_defect_le.frame_vanishing_and_independence hψ).1 _ (reduce_lie_equations_ne_zero 0), matrix_family_bilinear_form_smul_right,
      binary_sum_comm, pairing_add_self, transfer_preserves_size, local_test_integral_sq h hG u₀,
      show matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.G' (lie_preservation_equations 1)) = _ from
        (fiber_map_dist_and_add h hG O.T (lift_mem_prime_fiber h hG O 1 0) (lift_mem_prime_fiber h hG O 1 1)).2.2]
    simp [show matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0))) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1))) = 0 from
      raised_pairing_eq_zero h hG (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable]
  have le : Le q fun E => RationalSymplecticTransport η' l' • witt_lift_matrix_condition W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, finite_index_system_data, i₂⟩ := uniform_pair_iff.1 (uniform_observable_of_uniform_pair (p := p) (j := j))
    have plus := bou_100.parameter_condition_of_local (Z := exi_114 (relation_term_family p j 0 1) (prime_power_residue_family p j 2))
        ((box_cone_and_is_closed_of_bounded_parameters _).1.box _
          (((box_cone_and_is_closed_of_bounded_parameters _).1.smul (prime_power_modulus_comparison p l') _ (bounded_parameter_set_of_loc finite_index_system_data.1)).mono (coordinate_pair_relation _ _)) _
          (hu.fix.mono (observable_relation_prime_power_zero_one _ _))) uniform_observable_of_uniform_pair.1
    have e := smul_local_average τ plus (exists_aeval_compatible_specialization η' l')
    rw [fixed, scaled_projection_difference finite_index_system_data i₂.symm hu.fix (unique_index_of_valuation_lt_one h' ▸ le_add_self), unique_index_of_valuation_lt_one h',
      add_tsub_cancel_right, hΦ.cut (hΦ.exists_base_coordinates_of_galois_stable_line h hG), split, ← h_arg_11001, smul_box_add, smul_box_add, smul_comm,
      smul_comm τ, smul_local_observable τ finite_index_system_data.1, eqv τ _ u₀, (equivariant_filtration_up_succ h hG).eqv τ _ u₁, t₀, t₁, t₂, binary_sum_comm,
      binary_sum_comm (_ • witt_lift_matrix_condition W _)] at e
    have u₃ : siegel_uniformization_1 (exi_114 (exi_114 (prime_power_residue_family p j 1) fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) (prime_power_residue_family p j 2)) :=
      uniform_comp_bijective uniform_observable_of_uniform_pair (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have paired_splitting_comparison := (uniform_pair_iff.1 (uniform_pair_iff.1 u₃).1).2.1
    have sh := dense_action_trace_bound h_le_391.eqv ((hG.lifted_filtration_properties h j.le_succ).2.2.1.smul (RationalSymplecticTransport η' l')) u₃
      (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ paired_splitting_comparison) (eqv.exists_base_coordinates_of_galois_stable_line paired_splitting_comparison)
    obtain ⟨-, h_arg_7358, i₁⟩ := uniform_pair_iff.1 (uniformization_swap_trace (uniform_observable_of_uniform_pair (p := p) (j := j)))
    have arithmetic_parameter_bound_3 : bou_100 (relation_term_family p j 0 2) (RationalSymplecticTransport η' l' • witt_lift_matrix_condition W (prime_power_residue_family p j 2)) :=
      ((box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_set_of_loc finite_index_system_data.1)).mono (coordinate_pair_relation _ _)
    have projective_realization_bound := (eqv.exists_base_coordinates_of_galois_stable_line u₀).mono (observable_relation_prime_power_zero_one _ (prime_power_residue_family p j 2))
    have h_loc_11750 := (eqv.exists_base_coordinates_of_galois_stable_line paired_splitting_comparison).mono (observable_relation_comp_1 (relation_term_family p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      indep_dist_and_assoc i₁ (y := y) (y' := y') (h_le_391.preserved_under_nonneg_shift _ u₁) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line u₁) hy hy'
    have base : (q fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) ⊞₂ RationalSymplecticTransport η' l' • witt_lift_matrix_condition W (prime_power_residue_family p j 2) =
        q (prime_power_residue_family p j 0) ⊞₂ RationalSymplecticTransport η' l' • witt_lift_matrix_condition W (prime_power_residue_family p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ h_loc_11750 _ arithmetic_parameter_bound_3) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ projective_realization_bound _ arithmetic_parameter_bound_3)).1,
        (cancel h_loc_11750 arithmetic_parameter_bound_3).2, (cancel projective_realization_bound arithmetic_parameter_bound_3).2, ← e, dist_eq_zero, binary_sum_comm _ (q _), binary_sum_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing h_arg_7358 hE
    obtain rfl : prime_power_lift_condition_reindex g (prime_power_residue_family p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : prime_power_lift_condition_reindex g (prime_power_residue_family p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box_add] at this
    rwa [eqv g _ paired_splitting_comparison, eqv g _ u₀, smul_comm, smul_local_observable g finite_index_system_data.1] at this
  refine ⟨hψ, equivariant_filtration_assignment_of_approx, le, h_loc_2936, ?_, fun L hL => ?_⟩
  · have minpoly_eq_of_monic_irreducible : q₀ ∈ local_model_submodule_2 G 1 := h_arg_11001 ▸ mem_fiber_of_witness (fiber_single_of_pairing_eq h hG 1 0 eqv le h_loc_2936)
    have mG := (fiber_closed_box_cone h hG (1 : fib_100 p j)).1.smul (RationalSymplecticTransport η' l') _ (lift_mem_prime_fiber h hG O 1 1)
    have e : O.transfer_invariant_valuation_predicate Φ = RationalSymplecticTransport η' l' • O.G' (lie_preservation_equations 1) ⊞₂ O.transfer_invariant_valuation_predicate q₀ := by
      rw [← O.T.map_nnreal_smul_1, split]
      exact (fiber_map_dist_and_add h hG O.T mG minpoly_eq_of_monic_irreducible).2.1
    obtain ⟨adj_100, the_104⟩ := O.fiber_compatibility_and_weight h hG 1 1
    have off : ∀ {y : W.M.F}, bou_100 (prime_power_residue_family p j 0) y → (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) 1).uniform_polynomial_criterion W y := fun hy => by
      rw [fiber_nilpotent_generators_1, map_one]
      exact uniform_polynomial_criterion_iff.2 (((prime_power_residues_general_position 0).supported_on_of_depends_on hy).exists_common_exceptional_integer (by simp [log_index_eq_iff]))
    have par := fun {y} hy => (elimination_data_of_compatible_pair (x := y) adj_100 hy).bilinear_rat_smul_left (RationalSymplecticTransport η' l')
    have k₀ := (box_cone_of_compatible_pair adj_100).smul (RationalSymplecticTransport η' l') _ (the_104 _ (off ((equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₀))).1
    have k₁ := (O.weighted_matrix_condition_and_pairing_zero h hG hψ 1 1 (reduce_lie_equations_ne_zero (j := j) 0)).1
    have h_loc_3277 := fun a => O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η' l') _ (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero a))
    rw [hΦ.transfer_invariant_valuation_predicate, prime_model_pair, smul_metric_cone_box, ← add_frame_right_comm hψ (h_loc_3277 0) (h_loc_3277 1) (reduce_lie_equations_ne_zero 0),
      binary_sum_comm _ (O.transfer_invariant_valuation_predicate q₀)] at e
    rw [h_arg_11001, ← reduce_lie_equation (j := j), ← dist_eq_zero, ← MetricCone.HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 adj_100 (RationalSymplecticTransport η' l'))
      (par (the_104 _ (off f₀)).1) (par ((box_cone_of_compatible_pair adj_100).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := PrimeIndexedMeasures.exists_disjoint_reindexing u₀ hL
    have p₁ := residue_profile_equivariant (D := D) (j := j + 1)
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') hψ)
    have p₂ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') (measurable_bounded_on_fundamental_interval.const (p := p) 0)
    rw [← eqv g _ u₀, ← invariant_form_equiv _ g _ u₀, coefficient_bound_of_algebraic_independence, ← p₁.eqv g _ u₀, h_arg_11001]
    refine PrimeIndexedMeasures.square_corner_bounds_smul_1 g
      (le_antisymm (le_trans (weighted_pairing_mono fun t => ?_) hΦ.mab_100.le) (matrix_weight_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.meromorphic_data]
    have x₀ := (box_cone_and_is_closed_of_bounded_parameters _).1.smul t _ (polar_and_bounded_of_uniformization (W := W) u₀).2
    have x₁ := (box_cone_and_is_closed_of_bounded_parameters _).1.smul t _ (polar_and_bounded_of_uniformization (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, mem_polar_cone_1 x → bou_100 (prime_power_residue_family p j 1) x → mem_polar_cone_1 (x ⊞₂ t • invariant_form_matrix W (j + 1) (prime_power_residue_family p j 1)) →
        bou_100 (prime_power_residue_family p j 0) y →
          filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) ((x ⊞₂ y) ⊞₂ t • prime_coordinate W j) = y ⊞₂ t • invariant_form_matrix W (j + 1) (prime_power_residue_family p j 0) :=
      fun mem_succ_of_bounded_iteration fx h_loc_22008 exists_map_of_commuting_action => by
        have h_loc_5030 := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ exists_map_of_commuting_action _ x₀
        rw [prime_coordinate, binary_sum_comm (invariant_form_matrix W _ _), smul_metric_cone_box,
          (polar_cone_of_indep ind.symm mem_succ_of_bounded_iteration ((polar_and_bounded_of_uniformization u₁).1.smul t) h_loc_22008 fx x₁ exists_map_of_commuting_action x₀).2.2,
          filtration_add_independent ind.symm (fun _ _ e => e) h_loc_22008 ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ fx _ x₁) h_loc_5030, filtration_level_condition_bounded_filtration_map,
          pro_108 ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) h_loc_5030]
    have length_sq_le := ((O.exists_successor_lift h hG).smul h hG (RationalSymplecticTransport η' l')).mab_100 _ u₁
    rw [← pr (h_le_391.preserved_under_nonneg_shift _ u₁) (h_le_391.eqv.exists_base_coordinates_of_galois_stable_line u₁)
        ((length_sq_le.admissible_ray_of_local_bounds u₁ hp (measurable_bounded_transform ((measurable_bounded_on_fundamental_interval.const 0).smul _))).1 t) f₀,
      ← pr ((residue_profile_equivariant p₂).preserved_under_nonneg_shift _ u₁) ((residue_profile_equivariant (D := D) p₂).eqv.exists_base_coordinates_of_galois_stable_line u₁)
        (((square_corner_refl _ _).admissible_ray_of_local_bounds u₁ hp p₂).1 t) (p₁.eqv.exists_base_coordinates_of_galois_stable_line u₀), ← split,
      binary_sum_comm (residue_profile_mem D _ _ (prime_power_residue_family p j 1))]
    exact ((lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters (prime_power_residue_family p j 0)).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
