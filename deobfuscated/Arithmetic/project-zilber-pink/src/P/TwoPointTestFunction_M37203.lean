module

public import P.FixedPairDecomposition_M88096

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (boundary_add_top_eq_zero)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (mat_100 signed_indicator_eq_and_abs)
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

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem bilinear_form_average (h : ∀ i, c ≤ matrix_family_bilinear_form (u i) z) (N : ℕ) : c ≤ matrix_family_bilinear_form (disjoint_average_norm_dist_bounds u N) z := by
  refine le_trans ?_ ((average_pairing_and_variance u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [Had_100 X] in
theorem bilinear_lower_bound_of_tendsto (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ matrix_family_bilinear_form (u i) z) : c ≤ matrix_family_bilinear_form x z := by
  have hc : Continuous fun y : X => matrix_family_bilinear_form y z := by unfold matrix_family_bilinear_form isi_100; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def prime_model_pair (O : PrimeLinearModel D η l G) (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : O.T.N.F :=
  RationalSymplecticTransport η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (exists_bounded_degree_map η l) (reduce_finsupp_mod_prime a)
def scale_transition_filtration (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) : W.M.F :=
  coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) (prime_power_residue_family p j 0) ⊞₂ coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) 0 (prime_power_residue_family p j 1)

theorem bilinear_form_le_transfer_1 (O : PrimeLinearModel D η l G) (u u' : W.M.F) : matrix_family_bilinear_form u u' ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') :=
  O.T.transfer_invariant_valuation_predicate.bilinear_le_adjoint_transform u u'
theorem transfer_preserves_size (O : PrimeLinearModel D η l G) (u : W.M.F) : isi_100 (O.transfer_invariant_valuation_predicate u) = isi_100 u :=
  O.T.transfer_invariant_valuation_predicate.integral_test_invariant_2 u
variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem equivariant_filtration_up_succ : EquivariantFiltrationAssignment (G.up (j + 1)) :=
  (hG.lifted_filtration_properties h j.le_succ).1
theorem valuation_predicate_add_lifts {a b : ℕ} (hab : a ≠ b) :
    O.G' (lie_preservation_equations a) ⊞₂ O.G' (lie_preservation_equations b) = O.transfer_invariant_valuation_predicate (G.up (j + 1) (prime_power_residue_family p j a) ⊞₂ G.up (j + 1) (prime_power_residue_family p j b)) := by
  have e := transfer_pair_reduction O h hG 1 hab
  rw [fiber_reduction_term, sum_pair_eq_binary_sum hab] at e
  exact e
theorem pair_add_of_nonzero_reductions {a b : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (hb : reduce_finsupp_mod_prime b ≠ 0) : O.Z.independence_condition
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.admissible_locus_structure.cone.box _ (O.image_condition_of_nonzero_reduction h hG ha) _ (O.image_condition_of_nonzero_reduction h hG hb)
theorem local_test_integral_sq {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : isi_100 (G.up (j + 1) L) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
    by
  rw [ReductionCompatible.up]
  exact hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))
theorem raised_pairing_eq_zero {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    matrix_family_bilinear_form (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, finite_index_system_data, ind⟩ := uniform_pair_iff.1 hL
  have n := equivariant_filtration_up_succ h hG
  exact bilinear_form_eq_zero_of_indep ind (n.preserved_under_nonneg_shift _ u₁) (n.eqv.exists_base_coordinates_of_galois_stable_line u₁) (n.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)
theorem linear_coeff_square_eq : isi_100 (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1)) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  have u := (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  rw [valuation_predicate_add_lifts O h hG zero_ne_one, transfer_preserves_size, norm_add_sq_1, local_test_integral_sq h hG (uniform_pair_iff.1 u).1,
      local_test_integral_sq h hG (uniform_pair_iff.1 u).2.1,
    raised_pairing_eq_zero h hG u]
  ring
theorem pair_norm_sq_eq_add_integral : isi_100 (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 =
    RationalSymplecticTransport η l ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p := by
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have k := ((O.Z.admissible_locus_structure.cone.smul (RationalSymplecticTransport η l) _
    (pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero (p := p) (j := j) 0) (reduce_lie_equations_ne_zero (p := p) (j :=
        j) 1))).frame_vanishing_and_independence hψ).1 _ (reduce_lie_equations_ne_zero (p := p) (j := j) 0)
  rw [prime_model_pair, norm_add_sq_1, k, gauss_valuation_smul, mul_pow, linear_coeff_square_eq O h hG, ← pairing_self_eq_norm_sq,
      O.Z.bilinear_form_eq_integral_mul hψ hψ (reduce_lie_equations_ne_zero (p := p) (j := j) 0), O.exists_computable_theta_level h hG]
  ring
omit hG in
theorem integral_product_bound_1 : isi_100 (scale_transition_filtration D η l j) ^ 2 =
    RationalSymplecticTransport η l ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p := by
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have h0 : measurable_bounded_on_fundamental_interval p (0 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 0
  have n746359 : EquivariantFiltrationAssignment (coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) (exists_bounded_degree_map η l)) := residue_profile_equivariant fun i => measurable_bounded_transform hψ i
  have power_bounds_of_rank_le : EquivariantFiltrationAssignment (coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) 0) := residue_profile_equivariant fun i => measurable_bounded_transform h0 i
  rw [scale_transition_filtration, norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, pairing_same_level h hψ hψ u₀, pairing_same_level h h0 h0 u₁,
    bilinear_form_eq_zero_of_indep ind (n746359.preserved_under_nonneg_shift _ u₀) (n746359.eqv.exists_base_coordinates_of_galois_stable_line u₀) (power_bounds_of_rank_le.eqv.exists_base_coordinates_of_galois_stable_line u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem fiber_embedding_bound (g : fib_100 p j) (a : ℕ) : fiber_weight_condition_1 G g (Finsupp.single a (-1)) ((fiber_nilpotent_generators_1 even_embedding g a).exi_106 W) := by
  have e := fiber_weight_even_embedding h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [even_embedding_counterexample_bound, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem two_point_bound_eq_one_bound (i : ℕ) : GermExpressionBound (fiber_index_right p j i) {0, 1} = GermExpressionBound 1 {0, 1} := by
  have e := (paired_coordinate_update (p := p) (j := j) i).2.2
  exact germ_pair_congr (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem prime_scale_pair_relation (i : ℕ) : fiber_weight_condition_1 G (fiber_index_right p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (prime_scale_element W j (2 * i + 2) (2 * i + 3)) := by
  rw [← paired_index_condition_eq, even_embedding_uniform_bound _ zero_ne_one]
  exact (fiber_embedding_bound h hG _ 0).box h hG (fiber_embedding_bound h hG _ 1)
variable {O} {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem two_point_condition_rescale (hu : fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (prime_power_modulus_comparison p l)) u) (i : ℕ) :
    fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η l)) (local_filtration_transform j (exists_aeval_compatible_specialization η l) u i) := by
  have hb := (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu).box h hG ((prime_scale_pair_relation h hG i).smul h hG (exists_aeval_compatible_specialization η l))
  unfold local_filtration_transform
  refine transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i) ?_
  convert hb using 1
  rw [pair_weight_eq_add_single zero_ne_one, pair_weight_eq_add_single zero_ne_one, unique_index_of_valuation_lt_one h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem eventually_plane_integral_estimate (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) u) (i : ℕ) :
    isi_100 (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (local_filtration_transform j (exists_aeval_compatible_specialization η l) u i)) (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) := by
  set g := fiber_index_right p j i
  set n : ℕ → W.M.F := fun k => (fiber_nilpotent_generators_1 even_embedding g k).exi_106 W
  set θ := exists_aeval_compatible_specialization η l
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have ha := hb.hp.ind_100 hS
  have ha' := hb.hm.ind_100 hS
  have e0 := reduce_lie_equations_ne_zero (p := p) (j := j) 0
  have e1 := reduce_lie_equations_ne_zero (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, matrix_family_bilinear_form x z + matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form (x ⊞₂ y) z := fun x y z => by
    simpa only [matrix_family_pairing_comm _ z] using pairing_box_add_of_opposite z x y
  have index_mem : ∀ k, n k ∈ local_model_submodule_2 G g := fun k => mem_fiber_of_witness (fiber_embedding_bound h hG g k)
  have image_mem_span : O.transfer_invariant_valuation_predicate (local_filtration_transform j θ u i) = O.transfer_invariant_valuation_predicate u ⊞₂ θ • (O.transfer_invariant_valuation_predicate (n 0) ⊞₂ O.transfer_invariant_valuation_predicate (n 1)) := by
    have a : O.transfer_invariant_valuation_predicate (local_filtration_transform j θ u i) = O.transfer_invariant_valuation_predicate u ⊞₂ O.transfer_invariant_valuation_predicate (θ • prime_scale_element W j (2 * i + 2) (2 * i + 3)) :=
      (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu.lift_single_coordinate_1))
        (mem_fiber_of_witness ((prime_scale_pair_relation h hG i).smul h hG θ))).2.1
    have b : O.transfer_invariant_valuation_predicate (prime_scale_element W j (2 * i + 2) (2 * i + 3)) = O.transfer_invariant_valuation_predicate (n 0) ⊞₂ O.transfer_invariant_valuation_predicate (n 1) := by
      rw [← paired_index_condition_eq, even_embedding_uniform_bound _ zero_ne_one]; exact (fiber_map_dist_and_add h hG O.T (index_mem 0) (index_mem 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.transfer_invariant_valuation_predicate.action_smul _ _)
  have h_lt_7 : ∀ k m, m < 2 → matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (n k)) (O.G' (lie_preservation_equations m)) = if k = m then -(j * det_scaled_evaluations_eq_smul η) else 0 := by
    intro k m hm
    have bounded_rename_monomial_mul_var := reduce_fiber_coordinate_ne_zero g m
    have on : ∀ {x : W.M.F},
        bou_100 (even_coordinate_form (exists_fraction_of_adjoin_eq g m)) x → (fiber_nilpotent_generators_1 even_embedding g m).power_series_evaluation_condition x := fun hx => hx.on (even_embedding_coordinate_form g m).ge
    have h_le_3056 := on ((equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero bounded_rename_monomial_mul_var))
    rw [← (paired_coordinate_update i).2.2 m (by omega) (by omega), matrix_family_pairing_comm]
    refine ((fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (PrimeLinearModel.single_weight_up h hG g m)) (index_mem k)).2.2).trans ?_
    split_ifs with global_bound_of_local_estimates_1
    · subst global_bound_of_local_estimates_1
      have e := PrimeLinearIndependence_1.odd_coordinate_eq_neg_mul h hG g k
      rw [(PrimeLinearIndependence_1.elimination_data_of_generators (on ((hG.invariant_valuation_filtration h).eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero bounded_rename_monomial_mul_var)))).pairing_box_add_of_opposite (PrimeLinearIndependence_1.low_term_cancel _)
        (PrimeLinearIndependence_1.elimination_data_of_generators h_le_3056), matrix_family_pairing_comm _ (val_166 _ _ _ _ _), (hG.exists_compatible_cone_pencil h (uniformization_of_reduction_ne_zero bounded_rename_monomial_mul_var)).2.1] at e
      linarith
    refine bilinear_form_eq_zero_of_polar_1 ((equivariant_filtration_up_succ h hG).preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero bounded_rename_monomial_mul_var)) h_le_3056 ?_
    simp only [FilteredNilpotentGenerators.uniform_polynomial_criterion, n, fiber_nilpotent_generators_1, FilteredNilpotentGenerators.exi_106, inv_smul_smul]
    refine (supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top) : supported_on_variables _ (finite_coordinate_element W _)).exists_common_exceptional_integer
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact global_bound_of_local_estimates_1 (even_embedding.injective (congrArg Prod.snd e : even_embedding m = even_embedding k)).symm
  have ms : ∀ k, matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (n k)) (O.Z.F (exists_bounded_degree_map η l) (reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j))) =
      -(if k = 0 then ∫ μ, (exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (paired_coordinate_update i).2.2 0 (by omega) (by omega)]; exact (O.paired_integrals_eq_diagonal h hG hψ _ k 0).2
  have eventually_weighted_matrix_condition := pair_add_of_nonzero_reductions O h hG e0 e1
  have coordinate_condition_comp : ∀ {γ}, measurable_bounded_on_fundamental_interval p γ → ∀ {d : finite_coordinate_space p},
      d ≠ 0 → matrix_family_bilinear_form (O.Z.F γ d) (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1)) = 0 :=
    fun hγ _ hd => (matrix_family_pairing_comm _ _).trans ((eventually_weighted_matrix_condition.frame_vanishing_and_independence hγ).1 _ hd)
  have is_unit_det_of_mem_group := hu.transfer_invariant_valuation_predicate
  rw [← reduce_lie_equation, ← reduce_lie_equation] at is_unit_det_of_mem_group
  have ind := linear_independent_single_pair (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← reduce_lie_equation (p := p) (j := j) 0, ← reduce_lie_equation (p := p) (j := j) 1] at ind
  have bV : prime_power_modulus_comparison p l * RationalSymplecticTransport η l * (2 * (j * det_scaled_evaluations_eq_smul η)) ≤
      matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (RationalSymplecticTransport η l • (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1))) := by
    rw [is_unit_det_of_mem_group]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [bilinear_form_smul_invariant, pairing_self_eq_norm_sq, linear_coeff_square_eq O h hG, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, coordinate_condition_comp ha e0, coordinate_condition_comp ha' e1]
    simp
  have bind_map_algebra_map : ∫ μ, (S.indicator h_arg_3299 μ * exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m ≤
      matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.Z.F (exists_bounded_degree_map η l) (reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j))) := by
    rw [is_unit_det_of_mem_group]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [bilinear_form_smul_left, matrix_family_pairing_comm _ (O.Z.F (exists_bounded_degree_map η l) _), coordinate_condition_comp hψ e0, O.Z.bilinear_form_eq_integral_mul ha hψ e0,
        O.Z.bilinear_eq_zero_of_linear_independent ha' hψ ind]
    simp
  have bN : ∀ k, RationalSymplecticTransport η l * ((if k = 0 then -(j * det_scaled_evaluations_eq_smul η) else 0) + if k = 1 then -(j * det_scaled_evaluations_eq_smul η) else 0) -
      (if k = 0 then ∫ μ,
          (exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m else 0) ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (n k)) (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) := fun k => by
    refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
    rw [matrix_family_bilinear_form_smul_right, ms k, ← h_lt_7 k 0 (by norm_num), ← h_lt_7 k 1 (by norm_num)]
    have := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate (n k)) (O.G' (lie_preservation_equations 0)) (O.G' (lie_preservation_equations 1))
    have := (RationalSymplecticTransport η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.measure_compl_ico_eq_zero
  have hint : ∫ μ, (S.indicator h_arg_3299 μ * exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (exists_bounded_degree_map η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).integrable_comp_measurable hm)
      ((hψ.integrable_comp_measurable hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.fundamental_interval_upper_bound h hA hμ
  have h_loc_21314 := pair_norm_sq_eq_add_integral O h hG
  rw [← O.exists_computable_theta_level h hG] at h_loc_21314
  have exi_122 := bN 0
  have evr_100 := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at exi_122 evr_100
  have h_loc_472 := mul_le_mul_of_nonneg_left (le_trans (add_le_add exi_122 evr_100) (sup _ _ _)) θ.coe_nonneg
  rw [image_mem_span]
  refine le_trans ?_ (sup _ _ _)
  rw [bilinear_form_smul_left]
  have bu : _ ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) := le_trans (add_le_add bV bind_map_algebra_map) (pairing_box_add_of_opposite _ _ _)
  rw [show ((prime_power_modulus_comparison p l : ℝ≥0) : ℝ) = RationalSymplecticTransport η l + θ by rw [unique_index_of_valuation_lt_one h, NNReal.coe_add], hint] at bu
  rw [h_loc_21314]
  ring_nf at bu h_loc_472 ⊢
  linarith
structure TwoPointTestFunction (O : PrimeLinearModel D η l G) (u Φ : W.M.F) : Prop where
  eventually_one_le_weighted_norm_sq : Φ ∈ reduction_fiber_set G 1 {0, 1} (RationalSymplecticTransport η l)
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Φ = prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)
  on : supported_on_variables (prime_index_block p j 0 1) Φ
  mab_100 : SquareCornerBounds (prime_coordinate W j) Φ (scale_transition_filtration D η l j)
  cut : bou_100 (relation_term_family p j 0 1) Φ → mat_100 W (exists_aeval_compatible_specialization η l) u = Φ

theorem exists_ultralimit_functional (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) u) : ∃ Φ, TwoPointTestFunction O u Φ := by
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have ha := hb.hp.ind_100 hS
  have ha' := hb.hm.ind_100 hS
  obtain ⟨u₀, u₁, -⟩ := uniform_pair_iff.1 (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨C,
      hC⟩ := compare_local_measure_profiles D (by linarith [h.meromorphic_data]) (measurable_bounded_transform ha) (measurable_bounded_transform ha')
          (exists_aeval_compatible_specialization η l) hu.fix
    hu.mab_100 (ξ := scale_transition_filtration D η l j) (by
      rw [scale_transition_filtration, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence]
      congr 1
      · exact residue_profile_congr D (measurable_bounded_transform hψ) (fun i =>
          (measurable_bounded_transform ha i).fg_adjoin_and_is_transcendence_basis measurable_const)
          (fun i hi μ hμ => (hb.localized_indicator_weight_sub_eq h hA hi hμ).1.symm) u₀
      · exact residue_profile_congr D (measurable_bounded_transform (measurable_bounded_on_fundamental_interval.const 0)) (fun i => (measurable_bounded_transform ha' i).fg_adjoin_and_is_transcendence_basis
          measurable_const) (fun i hi μ hμ => (hb.localized_indicator_weight_sub_eq h hA hi hμ).2.symm) u₁)
  set ξ := prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)
  set v := local_filtration_transform j (exists_aeval_compatible_specialization η l) u with wed_100
  set b : ℕ → ℕ → W.M.F := fun m N => disjoint_average_norm_dist_bounds (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have combine_algebra_blocks : ∀ m N, fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η l)) (b m N) :=
    fun m N => fiber_weight_condition_1.invariant_family_of_coefficient_bounds h hG (fun i => two_point_condition_rescale h hG hu.lift_single_coordinate_1 (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [MetricCone X] (x y : X),
      dist x y ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 - 2 * matrix_family_bilinear_form x y :=
    fun x y => by unfold matrix_family_bilinear_form; ring
  have key : ∀ m N, dist (O.transfer_invariant_valuation_predicate (b m N)) ξ ≤ δ N ∧
      ∀ z, supported_on_variables (prime_index_block p j 0 1) z → weighted_pairing (prime_coordinate W j) z (scale_transition_filtration D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : isi_100 ξ ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (b m N)) ξ := by
      show _ ≤ matrix_family_bilinear_form (O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j (exists_aeval_compatible_specialization η l) u (m + i)) N)) _
      rw [adjoint_local_model_bound h hG O.T (fun i => mem_fiber_of_witness (two_point_condition_rescale h hG hu.lift_single_coordinate_1 (m + i)))]
      exact bilinear_form_average (fun i => eventually_plane_integral_estimate h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (abs_bilinear_form_le_1 (O.transfer_invariant_valuation_predicate (b m N)) ξ)
    rw [transfer_preserves_size] at c
    have n := integral_product_bound_1 (D := D) (j := j) h
    rw [← pair_norm_sq_eq_add_integral O h hG] at n
    have := matrix_norm_nonneg ξ
    have := matrix_norm_nonneg (b m N)
    have : isi_100 ξ ≤ isi_100 (b m N) := by nlinarith
    have := pow_le_pow_left₀ (matrix_norm_nonneg ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, transfer_preserves_size]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.transfer_invariant_valuation_predicate (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.transfer_invariant_valuation_predicate (b m N)) (O.transfer_invariant_valuation_predicate (b m' N')) :=
    fun m m' N N' => (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (combine_algebra_blocks m N)) (mem_fiber_of_witness (combine_algebra_blocks m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have h_loc_2779 : O.transfer_invariant_valuation_predicate Φ = ξ :=
      tendsto_nhds_unique ((O.T.transfer_invariant_valuation_predicate.action_map_lipschitz.continuous.tendsto Φ).comp hΦ) (tg 0)
  have h_loc_3641 : supported_on_variables (prime_index_block p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := exists_translate_dist_sq (p := p) (j := j) I'
    have cone := fixed_points_box_cone_is_closed (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (average_pairing_and_variance (fun i => v (m + i)) N).2.2.2 _ (cone.1.clo_100 cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact local_transform_support hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (combine_algebra_blocks 0)), h_loc_2779, h_loc_3641,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ h_loc_3641) (matrix_weight_nonneg _ _ _), fun h_loc_21328 => ?_⟩⟩
  have submodule_size_bound := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (relation_term_family p j 0 1)
  have independence_bounds_of_model_lifting_jump : ∀ i, (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).top W = (fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W := fun i => by
    simp only [FilteredNilpotentGenerators.top]; rw [← prime_model_unit_interval_spec i, ← prime_model_unit_interval_spec 0]
  have par : ∀ {y} i, bou_100 (relation_term_family p j 0 1) y →
      MetricCone.HomogeneousEliminationData ((fiber_nilpotent_generators (fiber_index_right p j i) 0 1).top W) ((fiber_nilpotent_generators (fiber_index_right p j i) 0 1).exi_106 W) y :=
    fun i hy => elimination_of_disjoint (hy.on (le_of_eq (prime_model_unit_interval_spec i).symm))
  have is_regular_prime_cast : ∀ y, bou_100 (relation_term_family p j 0 1) y → ∀ i, matrix_family_bilinear_form (v i) y = matrix_family_bilinear_form (v 0) y := by
    suffices ∀ y, bou_100 (relation_term_family p j 0 1) y → ∀ i,
        matrix_family_bilinear_form (v i) y = matrix_family_bilinear_form y u - exists_aeval_compatible_specialization η l * matrix_family_bilinear_form y ((fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have filtered_coefficient_height_estimate := par i hy
    unfold MetricCone.HomogeneousEliminationData at filtered_coefficient_height_estimate
    rw [matrix_family_pairing_comm, ← independence_bounds_of_model_lifting_jump i, wed_100, local_filtration_transform, ← paired_index_condition_eq, ((par i hu.fix).symm.bilinear_rat_smul_left (exists_aeval_compatible_specialization η l)).pairing_box_add_of_opposite
      (compatible_pair_smul_1 (boundary_add_top_eq_zero _) _) ((par i hy).symm.bilinear_rat_smul_left _), matrix_family_bilinear_form_smul_right]
    linear_combination (exists_aeval_compatible_specialization η l : ℝ) * filtered_coefficient_height_estimate
  have nb : ∀ i, isi_100 (v i) ≤ isi_100 u + exists_aeval_compatible_specialization η l * isi_100 ((fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W) := fun i => by
    rw [wed_100, local_filtration_transform, ← paired_index_condition_eq, ← independence_bounds_of_model_lifting_jump i, (norm_pairing_dist_of_sum_eq_zero (boundary_add_top_eq_zero _)).1, ← gauss_valuation_smul]
    simpa [isi_100] using dist_translate_scaled_sum u (exists_aeval_compatible_specialization η l • (fiber_nilpotent_generators (fiber_index_right p j i) 0 1).exi_106 W) 0 0
  have pc := closed_cone_projection_spec submodule_size_bound.1 submodule_size_bound.2 (v 0)
  set P := proj {y : W.M.F | bou_100 (relation_term_family p j 0 1) y} (v 0)
  have h_loc_10573 : ∀ z : W.M.F, Continuous fun y => matrix_family_bilinear_form y z := fun z => by unfold matrix_family_bilinear_form isi_100; fun_prop
  have transform_root_certificate : isi_100 P ^ 2 ≤ matrix_family_bilinear_form Φ P :=
    ge_of_tendsto ((h_loc_10573 _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => is_regular_prime_cast P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((average_pairing_and_variance (fun i => v (0 + i)) N).1 _))
  have h_loc_13366 : ∀ N,
      isi_100 (b 0 N) ^ 2 ≤ matrix_family_bilinear_form (v 0) Φ + (isi_100 u + exists_aeval_compatible_specialization η l * isi_100 ((fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (average_pairing_and_variance (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        isi_100 (b 0 N) ^ 2 + isi_100 (v (0 + i)) ^ 2 -
      2 * matrix_family_bilinear_form (v (0 + i)) (b 0 N) by rw [e, matrix_family_pairing_comm]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), matrix_family_bilinear_form (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (matrix_family_bilinear_form (v 0) Φ + (isi_100 u + exists_aeval_compatible_specialization η l * isi_100 ((fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := pairing_sub_le_dist_mul_norm (v (0 + i)) (b 0 N) Φ
        rw [is_regular_prime_cast Φ h_loc_21328] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (isi_100 : W.M.F → ℝ) := by unfold isi_100; fun_prop
  have t := tendsto_const_nhds (x := matrix_family_bilinear_form (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := isi_100 u + exists_aeval_compatible_specialization η l * isi_100 ((fiber_nilpotent_generators (fiber_index_right p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t h_loc_13366
  have := pc.2.2.2.2 Φ h_loc_21328
  have := e Φ P
  rw [signed_indicator_eq_and_abs (prime_model_unit_interval_spec 0) hu.fix (exists_aeval_compatible_specialization η l), paired_index_condition_eq]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
