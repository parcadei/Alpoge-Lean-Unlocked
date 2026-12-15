module

public import P.ExistsBaseCoordinatesOfGaloisStableLin_M01349

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (weighted_pairing_mono pairing_add_self bilinear_add_eq_right_of_indep)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (parameter_condition_of_local)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (scaled_projection_difference smul_local_average smul_bounded_filtration_map mem_polar_cone_iff_pairing_eq_zero filtration_add_independent equivariant_extension_spec)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

theorem exists_disjoint_reindexing {Γ : Type} [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem square_corner_bounds_smul_1 (g : residue_coordinate_space) {Ξ x y : W.M.F} (h : SquareCornerBounds Ξ x y) : SquareCornerBounds (g • Ξ) (g • x) (g • y) := by
  unfold SquareCornerBounds weighted_pairing at h ⊢
  simpa only [← smul_comm g _ Ξ, ← smul_box_add, _root_.dist_smul] using h
variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {u Φ : W.M.F}
include h hG
theorem TwoPointTestFunction.pair_cost_le_of_minimal (hΦ : TwoPointTestFunction O u Φ) : Φ ⊞₂ RationalSymplecticTransport η l • G.up (j + 1) (prime_power_residue_family p j 2) =
    lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2) • Φ ⊞₂ RationalSymplecticTransport η l • G.up (j + 1) (prime_power_residue_family p j 1) := by
  have ub := (fiber_closed_box_cone h hG (1 : fib_100 p j)).1
  have U : ∀ i, G.up (j + 1) (prime_power_residue_family p j i) ∈ local_model_submodule_2 G 1 := lift_mem_prime_fiber h hG O 1
  have R := fun i => ub.smul (RationalSymplecticTransport η l) _ (U i)
  have mv := hΦ.move h hG (transform_function_pair p j 1 2)
  have s₀ : exists_fraction_of_adjoin_eq (transform_function_pair p j 1 2) 0 = lie_preservation_equations 0 := swap_apply_generator 1 2 0
  have s₁ : exists_fraction_of_adjoin_eq (transform_function_pair p j 1 2) 1 = lie_preservation_equations 2 := swap_apply_generator 1 2 1
  have sU := reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line (prime_power_residues_general_position i).eventually_norm_sub_fderiv_le_second_variable
  have c := fun {a b : W.M.F} (ha : bou_100 (relation_term_family p j 1 2) a) (hb : bou_100 (relation_term_family p j 1 2) b) =>
    (indep_dist_and_assoc ((prime_power_residues_general_position 0).alg_100 (general_position_of_ne_1 (by norm_num)) (by simp [prime_index_block, log_index_eq_iff]))
      ((equivariant_filtration_up_succ h hG).preserved_under_nonneg_shift _ (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable) (F 0) ha hb).2
  refine dist_eq_zero.1 ((fiber_map_dist_and_add h hG O.T (ub.box _ (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η l) _
    (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero (j := j) a))
  have eventually_weighted_matrix_condition := fun a b => O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η l) _
    (pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero (j := j) a) (reduce_lie_equations_ne_zero (j := j) b))
  rw [(fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (R 2)).2.1, (fiber_map_dist_and_add h hG O.T sU (R 1)).2.1,
    Fin_101.MeasurePreservingSubmoduleMap.action_smul, Fin_101.MeasurePreservingSubmoduleMap.action_smul]
  change O.transfer_invariant_valuation_predicate Φ ⊞₂ _ = O.transfer_invariant_valuation_predicate (_ • Φ) ⊞₂ _
  rw [hΦ.transfer_invariant_valuation_predicate, mv.2.1, s₀, s₁, prime_model_pair, prime_model_pair, add_frame_right_comm (measurable_bounded_interval_profile η l) (eventually_weighted_matrix_condition 0 1) (k 2) (reduce_lie_equations_ne_zero 0),
    add_frame_right_comm (measurable_bounded_interval_profile η l) (eventually_weighted_matrix_condition 0 2) (k 1) (reduce_lie_equations_ne_zero 0), ← smul_metric_cone_box, ← smul_metric_cone_box]
  simp only [PrimeLinearModel.G', PrimeLinearModel.transfer_invariant_valuation_predicate]
  rw [← (fiber_map_dist_and_add h hG O.T (U 0) (U 1)).2.1, ← (fiber_map_dist_and_add h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (fiber_map_dist_and_add h hG O.T (U 0) (U 2)).2.1, ← (fiber_map_dist_and_add h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (observable_relation_prime_power_zero_one _ _)) ((F 2).mono (coordinate_pair_relation _ _)), binary_sum_comm (G.up _ (prime_power_residue_family p j 1)),
    c ((F 2).mono (coordinate_pair_relation _ _)) ((F 1).mono (observable_relation_prime_power_zero_one _ _))]
theorem TwoPointTestFunction.split (hΦ : TwoPointTestFunction O u Φ) : Φ = RationalSymplecticTransport η l • G.up (j + 1) (prime_power_residue_family p j 1) ⊞₂ filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ := by
  set g := lie_representation_of_adjoint_generation _ even_embedding (transform_function_pair p j 1 2)
  have n := equivariant_filtration_smul_1 (equivariant_filtration_up_succ h hG) (RationalSymplecticTransport η l)
  have A := fun i => n.preserved_under_nonneg_shift _ (prime_power_residues_general_position i).eventually_norm_sub_fderiv_le_second_variable
  have B := fun i => n.eqv.exists_base_coordinates_of_galois_stable_line (prime_power_residues_general_position i).eventually_norm_sub_fderiv_le_second_variable
  have e₀ : prime_power_lift_condition_reindex g (prime_power_residue_family p j 0) = prime_power_residue_family p j 0 := by rw [even_coordinate_form_equivariant]; exact congrArg even_coordinate_form (swap_apply_generator 1 2 0)
  have e₂ : prime_power_lift_condition_reindex g (prime_power_residue_family p j 1) = prime_power_residue_family p j 2 := by rw [even_coordinate_form_equivariant]; exact congrArg even_coordinate_form (swap_apply_generator 1 2 1)
  have complexity_functional_splitting : bou_100 (relation_term_family p j 0 2) (g • Φ) := by
    have := (hΦ.exists_base_coordinates_of_galois_stable_line h hG).smul g
    rwa [show prime_power_lift_condition_reindex g (relation_term_family p j 0 1) = exi_114 (prime_power_lift_condition_reindex g (prime_power_residue_family p j 0)) (prime_power_lift_condition_reindex g (prime_power_residue_family p j 1)) from rfl, e₀, e₂]
      at this
  have h_loc_15118 : bou_100 (relation_term_family p j 1 0) Φ :=
    (hΦ.exists_base_coordinates_of_galois_stable_line h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = filtration_level_condition_bounded_filtration_map (relation_term_family p j 1 0) (RationalSymplecticTransport η l • G.up (j + 1) (prime_power_residue_family p j 2) ⊞₂ Φ) := by
        rw [filtration_add_independent ((prime_power_residues_general_position 2).alg_100 (general_position_of_ne_1 one_ne_zero) (by simp [prime_index_block, log_index_eq_iff]))
          (fun _ _ e => e)
          (A 2) (B 2) h_loc_15118, filtration_level_condition_bounded_filtration_map, pro_108 ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) h_loc_15118]
    _ = filtration_level_condition_bounded_filtration_map (relation_term_family p j 1 0) (RationalSymplecticTransport η l • G.up (j + 1) (prime_power_residue_family p j 1) ⊞₂ g • Φ) := by
        rw [binary_sum_comm, hΦ.pair_cost_le_of_minimal h hG, binary_sum_comm]
    _ = _ := by
        rw [filtration_map_independent_sum ((prime_power_residues_general_position 1).alg_100 (general_position_of_ne_1 (by norm_num)) (by simp [prime_index_block, log_index_eq_iff]))
          (observable_relation_prime_power_zero_one _ _) (A 1) (B 1) complexity_functional_splitting, ← e₀, ← smul_bounded_filtration_map, e₀,
          (show bou_100 (prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ) from
            (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1) g e₀]
theorem TwoPointTestFunction.lift (hΦ : TwoPointTestFunction O u Φ) {a a' : ℝ → ℝ≥0} (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l) a a' u) :
    O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) (transport_along_observable (prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) Φ
  have hψ := measurable_bounded_interval_profile (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  have exists_map_of_commuting_action : bou_100 (prime_power_residue_family p j 0) y := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 Φ).1
  obtain ⟨eqv, h_arg_11001⟩ := equivariant_extension_spec u₀ exists_map_of_commuting_action
  set q := transport_along_observable (prime_power_residue_family p j 0) y
  have h_le_391 := equivariant_filtration_smul_1 (equivariant_filtration_up_succ h hG) (RationalSymplecticTransport η l)
  have a₁ := h_le_391.preserved_under_nonneg_shift _ u₁
  have b₁ := h_le_391.eqv.exists_base_coordinates_of_galois_stable_line u₁
  have h_loc_16674 := (equivariant_filtration_up_succ h hG).eqv
  have cf := fun {Γ : Type} (Z : characteristic_locus → Γ) => (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1
  have ny : mem_polar_cone_1 y := by
    rw [mem_polar_cone_iff_pairing_eq_zero, ← (indep_sum_polar_properties ind.symm a₁ b₁ exists_map_of_commuting_action).1, ← sp, ← mem_polar_cone_iff_pairing_eq_zero]
    exact hΦ.preserved_under_nonneg_shift
  have equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := exists_disjoint_reindexing u₀ hL
    rw [← eqv g _ u₀, h_arg_11001]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (prime_power_residue_family p j i) ∈ local_model_submodule_2 G 1 := lift_mem_prime_fiber h hG O 1
  have h_loc_3277 := fun a => O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η l) _
    (O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero (j := j) a))
  have h_loc_2936 : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (q L) (G.up (j + 1) L) = RationalSymplecticTransport η l * (j * det_scaled_evaluations_eq_smul η) := fun L hL => by
    obtain ⟨g, rfl⟩ := exists_disjoint_reindexing u₀ hL
    rw [← eqv g _ u₀, ← h_loc_16674 g _ u₀, bilinear_form_smul_invariant_1, h_arg_11001,
      ← bilinear_add_eq_right_of_indep ind.symm a₁ b₁ exists_map_of_commuting_action (h_loc_16674.exists_base_coordinates_of_galois_stable_line u₀), ← sp,
      ← (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (U 0)).2.2]
    have adj_100 := O.Z.adj_100 hψ (coordinate_projection_condition_2 0) (d := reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (by simp [reduce_lie_equation])
    have k := O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero (p := p) (j := j) 0)
    change matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate Φ) (O.G' (lie_preservation_equations 0)) = _
    rw [hΦ.transfer_invariant_valuation_predicate, prime_model_pair, matrix_family_pairing_comm, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (elimination_of_coord_ne_zero hψ (O.Z.admissible_locus_structure.cone.smul _ _
        (pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1))) (by simp [reduce_lie_equation]))
        (elimination_of_coord_ne_zero hψ k (by simp [reduce_lie_equation])), (k.frame_vanishing_and_independence hψ).1 _ (reduce_lie_equations_ne_zero 0), matrix_family_bilinear_form_smul_right,
      binary_sum_comm,
      pairing_add_self, transfer_preserves_size, local_test_integral_sq h hG u₀,
      show matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.G' (lie_preservation_equations 1)) = _ from (fiber_map_dist_and_add h hG O.T (U 0) (U 1)).2.2]
    simp [show matrix_family_bilinear_form (G.up (j + 1) (prime_power_residue_family p j 0)) (G.up (j + 1) (prime_power_residue_family p j 1)) = 0 from
      raised_pairing_eq_zero h hG (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable]
  have le : Le q fun E => RationalSymplecticTransport η l • witt_lift_matrix_condition W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, finite_index_system_data, i₂⟩ := uniform_pair_iff.1 (uniform_observable_of_uniform_pair (p := p) (j := j))
    have pl : admissible_parameter (prime_power_modulus_comparison p l • witt_lift_matrix_condition W (prime_power_residue_family p j 2) ⊞₂ u) :=
      bou_100.parameter_condition_of_local (Z := exi_114 (relation_term_family p j 0 1) (prime_power_residue_family p j 2)) ((cf _).box _
        (((cf _).smul _ _ (bounded_parameter_set_of_loc finite_index_system_data.1)).mono (coordinate_pair_relation _ _)) _ (hu.fix.mono (observable_relation_prime_power_zero_one _ _)))
      uniform_observable_of_uniform_pair.1
    have e := smul_local_average τ pl (exists_aeval_compatible_specialization η l)
    rw [fixed, scaled_projection_difference finite_index_system_data i₂.symm hu.fix (unique_index_of_valuation_lt_one h ▸ le_add_self), unique_index_of_valuation_lt_one h,
      add_tsub_cancel_right, hΦ.cut (hΦ.exists_base_coordinates_of_galois_stable_line h hG), sp, ← h_arg_11001, smul_box_add, smul_box_add, smul_comm, smul_comm τ,
      smul_local_observable τ finite_index_system_data.1, eqv τ _ u₀,
      h_loc_16674 τ _ u₁, t₀, t₁, t₂, binary_sum_comm, binary_sum_comm (_ • witt_lift_matrix_condition W _)] at e
    have u₃ : siegel_uniformization_1 (exi_114 (exi_114 (prime_power_residue_family p j 1) fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) (prime_power_residue_family p j 2)) :=
      uniform_comp_bijective uniform_observable_of_uniform_pair (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have paired_splitting_comparison := (uniform_pair_iff.1 (uniform_pair_iff.1 u₃).1).2.1
    obtain ⟨-, h_arg_7358, i₁⟩ := uniform_pair_iff.1 (uniformization_swap_trace (uniform_observable_of_uniform_pair (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : bou_100 (relation_term_family p j 0 2) a) (hb : bou_100 (relation_term_family p j 0 2) b) =>
      indep_dist_and_assoc i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (RationalSymplecticTransport η l) _ (bounded_parameter_set_of_loc finite_index_system_data.1)).mono (coordinate_pair_relation (prime_power_residue_family p j 0) _)
    have f₀ := (eqv.exists_base_coordinates_of_galois_stable_line u₀).mono (observable_relation_prime_power_zero_one _ (prime_power_residue_family p j 2))
    have f₁ := (eqv.exists_base_coordinates_of_galois_stable_line paired_splitting_comparison).mono (observable_relation_comp_1 (relation_term_family p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j 2 ω) ⊞₂ RationalSymplecticTransport η l • witt_lift_matrix_condition W (prime_power_residue_family p j 2) =
        q (prime_power_residue_family p j 0) ⊞₂ RationalSymplecticTransport η l • witt_lift_matrix_condition W (prime_power_residue_family p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, binary_sum_comm _ (q _), binary_sum_comm _ (q _)]
      exact (dense_action_trace_bound h_le_391.eqv ((hG.lifted_filtration_properties h j.le_succ).2.2.1.smul (RationalSymplecticTransport η l)) u₃ (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ paired_splitting_comparison)
        (eqv.exists_base_coordinates_of_galois_stable_line paired_splitting_comparison)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_disjoint_reindexing h_arg_7358 hE
    obtain rfl : prime_power_lift_condition_reindex g (prime_power_residue_family p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : prime_power_lift_condition_reindex g (prime_power_residue_family p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box_add] at this
    rwa [eqv g _ paired_splitting_comparison, eqv g _ u₀, smul_comm, smul_local_observable g finite_index_system_data.1] at this
  refine ⟨hψ, equivariant_filtration_assignment_of_approx, le, h_loc_2936, ?_, fun L hL => ?_⟩
  · have e : O.transfer_invariant_valuation_predicate Φ = RationalSymplecticTransport η l • O.G' (lie_preservation_equations 1) ⊞₂ O.transfer_invariant_valuation_predicate y := by
      rw [← O.T.map_nnreal_smul_1, sp]
      exact (fiber_map_dist_and_add h hG O.T ((fiber_closed_box_cone h hG 1).1.smul _ _ (U 1))
        (h_arg_11001 ▸ mem_fiber_of_witness (fiber_single_of_pairing_eq h hG 1 0 eqv le h_loc_2936))).2.1
    obtain ⟨adj_100, the_104⟩ := O.fiber_compatibility_and_weight h hG 1 1
    have off : ∀ {x : W.M.F}, bou_100 (prime_power_residue_family p j 0) x → (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) 1).uniform_polynomial_criterion W x := fun hx => by
      rw [fiber_nilpotent_generators_1, map_one]
      exact uniform_polynomial_criterion_iff.2 (((prime_power_residues_general_position 0).supported_on_of_depends_on hx).exists_common_exceptional_integer (by simp [log_index_eq_iff]))
    have par := fun {x} hx => (elimination_data_of_compatible_pair (x := x) adj_100 hx).bilinear_rat_smul_left (RationalSymplecticTransport η l)
    rw [hΦ.transfer_invariant_valuation_predicate, prime_model_pair, smul_metric_cone_box, ← add_frame_right_comm hψ (h_loc_3277 0) (h_loc_3277 1) (reduce_lie_equations_ne_zero 0), binary_sum_comm _ (O.transfer_invariant_valuation_predicate y)] at e
    rw [h_arg_11001, ← reduce_lie_equation (j := j), ← dist_eq_zero, ← MetricCone.HomogeneousEliminationData.dist_translate_scaled_sum (compatible_pair_smul_1 adj_100 (RationalSymplecticTransport η l))
      (par (the_104 _ (off exists_map_of_commuting_action)).1) (par ((box_cone_of_compatible_pair adj_100).box _
        ((box_cone_of_compatible_pair adj_100).smul _ _ (the_104 _ (off (h_loc_16674.exists_base_coordinates_of_galois_stable_line u₀))).1) _
        (O.weighted_matrix_condition_and_pairing_zero h hG hψ 1 1 (reduce_lie_equations_ne_zero 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_disjoint_reindexing u₀ hL
    have p₁ := residue_profile_equivariant (D := D) (j := j + 1)
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) hψ)
    have p₂ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η l) (measurable_bounded_on_fundamental_interval.const (p := p) 0)
    rw [← eqv g _ u₀, ← invariant_form_equiv _ g _ u₀, coefficient_bound_of_algebraic_independence, ← p₁.eqv g _ u₀, h_arg_11001]
    refine square_corner_bounds_smul_1 g (le_antisymm (le_trans (weighted_pairing_mono fun t => ?_) hΦ.mab_100.le) (matrix_weight_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.meromorphic_data]
    have x₀ := (cf _).smul t _ (polar_and_bounded_of_uniformization (W := W) u₀).2
    have x₁ := (cf _).smul t _ (polar_and_bounded_of_uniformization (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, mem_polar_cone_1 a → bou_100 (prime_power_residue_family p j 1) a → mem_polar_cone_1 (a ⊞₂ t • invariant_form_matrix W (j + 1) (prime_power_residue_family p j 1)) →
        bou_100 (prime_power_residue_family p j 0) b →
          filtration_level_condition_bounded_filtration_map (prime_power_residue_family p j 0) ((a ⊞₂ b) ⊞₂ t • prime_coordinate W j) = b ⊞₂ t • invariant_form_matrix W (j + 1) (prime_power_residue_family p j 0) :=
      fun nonarchimedean_sum_le_one_mul fa na' fb => by
        have h_loc_14024 := (cf _).box _ fb _ x₀
        rw [prime_coordinate, binary_sum_comm (invariant_form_matrix W _ _), smul_metric_cone_box,
          (polar_cone_of_indep ind.symm nonarchimedean_sum_le_one_mul ((polar_and_bounded_of_uniformization u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          filtration_add_independent ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) h_loc_14024, filtration_level_condition_bounded_filtration_map,
          pro_108 ((cf _).clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) h_loc_14024]
    rw [← pr a₁ b₁ (((((O.exists_successor_lift h hG).smul h hG (RationalSymplecticTransport η l)).mab_100 _ u₁).admissible_ray_of_local_bounds u₁ hp
        (measurable_bounded_transform ((measurable_bounded_on_fundamental_interval.const 0).smul _))).1 t) exists_map_of_commuting_action,
      ← pr ((residue_profile_equivariant p₂).preserved_under_nonneg_shift _ u₁) ((residue_profile_equivariant (D := D) p₂).eqv.exists_base_coordinates_of_galois_stable_line u₁)
        (((square_corner_refl _ _).admissible_ray_of_local_bounds u₁ hp p₂).1 t) (p₁.eqv.exists_base_coordinates_of_galois_stable_line u₀), ← sp,
      binary_sum_comm (residue_profile_mem D _ _ (prime_power_residue_family p j 1))]
    exact ((lipschitz_with_proj ((cf _).clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
