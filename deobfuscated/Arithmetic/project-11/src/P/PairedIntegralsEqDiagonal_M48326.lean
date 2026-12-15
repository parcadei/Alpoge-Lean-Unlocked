module

public import P.Measure_Prime_M21783
public import P.ExistsBranchedFibersAndPullback_M32343

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeMeasureIndependence
variable [W.IsDense] {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L)
include hγ hL
theorem coefficient_bound_smul (c : ℝ≥0) : coefficient_bound_of_algebraic_independence D η l j (c * ϱ) (c • γ) L = c • coefficient_bound_of_algebraic_independence D η l j ϱ γ L := by
  have frame_vanishing_and_independence := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, ← (residue_profile_add_smul frame_vanishing_and_independence frame_vanishing_and_independence c hL).2.1]
  congr 1
  funext i μ
  simp only [localized_weight_1, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem total_degree_add_le_of_le : coefficient_bound_of_algebraic_independence D η l j (ϱ + h_loc_11591) (γ + γ') L = coefficient_bound_of_algebraic_independence D η l j ϱ γ L ⊞₂ coefficient_bound_of_algebraic_independence D η l j h_loc_11591 γ' L := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, ← (residue_profile_add_smul (measurable_bounded_transform hγ) (measurable_bounded_transform hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [localized_weight_1, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem sq_distance_eq_integral (h : HomogeneousEliminationData p η l) :
    dist (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂rea_101 p := by
  have m := D.fundamental_measure_spec
  rw [D.measure_eq_real_line (by have := h.meromorphic_data; omega)] at m
  have := m.1
  rw [hγ.integral_sq_sub_eq m.2.1 hγ', dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, pairing_same_level h hγ hγ hL, pairing_same_level h hγ' hγ' hL,
    pairing_same_level h hγ hγ' hL]
  ring
end PrimeMeasureIndependence

private theorem integral_sq_sub_eq_zero_of_ae_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem tendsto_bilinear_form_1 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => matrix_family_bilinear_form (x n) b) atTop (𝓝 (matrix_family_bilinear_form a b)) := by
  simpa only [Function.comp_def] using (continuous_bilinear_form_1.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem tendsto_cone_add [Had_100 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (continuous_pair_add.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem square_corner_bounds_limit {K : Type} [Field K] {M : Fin_101.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, SquareCornerBounds Ξ (x n) (y n)) : SquareCornerBounds Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (matrix_weight_nonneg _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := weighted_dist_triangle Ξ a (x n) b
    have h₂ := weighted_dist_triangle Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [projected_distance_le_dist Ξ a (x n), projected_distance_le_dist Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace PrimeLinearModel
open PrimeLinearIndependence_1 hiding coefficient_bound_smul
open PrimeMeasureIndependence
variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem exists_successor_lift : O.Lift 1 0 (G.up (j + 1)) where
  frame_vanishing_and_independence := measurable_bounded_on_fundamental_interval.const 0
  equivariant_filtration_assignment_of_approx := (hG.lifted_filtration_properties h j.le_succ).1
  le := by simpa using (hG.lifted_filtration_properties h j.le_succ).2.2.1
  up_pairing_eq L hL := by simpa using bilinear_form_up_self h hG hL
  transfer_invariant_valuation_predicate := by rw [O.Z.map_eq_zero_of_condition (by simp), one_smul, box_zero_eq_top]
  mab_100 L hL := (hG.square_corner_bounds_succ h hL).2
theorem unit_lift : O.Lift 1 1 (reduction_compatible_succ G) where
  frame_vanishing_and_independence := measurable_bounded_on_fundamental_interval.const 1
  equivariant_filtration_assignment_of_approx := hG.filtration_assignment_equivariant h
  le := by simpa using hG.measure_le_matrix_condition h
  up_pairing_eq L hL := by simpa using (hG.exists_compatible_cone_pencil h hL).1
  transfer_invariant_valuation_predicate := by rw [O.exponential_bound_of_coefficient_estimate h hG (reduce_lie_equations_ne_zero 0), reduce_lie_equation, one_smul]
  mab_100 L hL := (hG.square_corner_bounds_succ h hL).1
variable {O} {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
theorem Lift.transfer_even_coordinate_form (hq : O.Lift ϱ γ q) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    O.transfer_invariant_valuation_predicate (q (even_coordinate_form a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduce_finsupp_mod_prime a) := by
  obtain ⟨g, rfl⟩ := exists_fiber_lift ha
  have move : ∀ {x : ReductionCompatible W (j + 1)}, Eqv x → O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.transfer_invariant_valuation_predicate (x (even_coordinate_form (lie_preservation_equations 0)))) = O.transfer_invariant_valuation_predicate (x (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))) :=
    fun hx => by rw [O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, hx.smul_even_coordinate g (reduce_lie_equations_ne_zero 0)]
  rw [← move hq.equivariant_filtration_assignment_of_approx.eqv, hq.transfer_invariant_valuation_predicate, ← O.map_step_move h hG hq.frame_vanishing_and_independence g (reduce_lie_equations_ne_zero 0), reduce_lie_equation, G',  G',
    ← move (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx.eqv, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_binary_sum, map_cone_smul]
  rfl
theorem Lift.lift_single_coordinate_1 (hq : O.Lift ϱ γ q) (g : fib_100 p j) (i : ℕ) : fiber_weight_condition_1 G g (Finsupp.single i ϱ) (q (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  fiber_single_of_pairing_eq h hG g i hq.equivariant_filtration_assignment_of_approx.eqv hq.le hq.up_pairing_eq
theorem Lift.independent_sum_matrix_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (q L) (q' L) = ϱ * h_loc_11591 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p := by
  have d := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) 0
  rw [hq.equivariant_filtration_assignment_of_approx.eqv.independent_sum_matrix_estimate hq'.equivariant_filtration_assignment_of_approx.eqv (uniformization_of_reduction_ne_zero d) hL, ← O.transfer_preserves_pairing h hG (hq.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le (hq'.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le,
    hq.transfer_even_coordinate_form h hG d, hq'.transfer_even_coordinate_form h hG d,
    (O.orthogonal_sum_pairing_expansion h hG (O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence d) (O.tensor_subspace_of_ne_zero h hG 1 hq'.frame_vanishing_and_independence d) _ _).1,
    O.Z.bilinear_form_eq_integral_mul hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence d, O.exists_computable_theta_level h hG]
theorem Lift.galois_family_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : siegel_uniformization_1 L) :
    dist (q L) (q' L) = dist (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq,
    hq.independent_sum_matrix_estimate h hG hq hL, hq'.independent_sum_matrix_estimate h hG hq' hL, hq.independent_sum_matrix_estimate h hG hq' hL, pairing_same_level h hq.frame_vanishing_and_independence hq.frame_vanishing_and_independence hL,
    pairing_same_level h hq'.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL, pairing_same_level h hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL]
theorem Lift.plane_interpolation_bound (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[rea_101 p] γ') {L} (hL : siegel_uniformization_1 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.galois_family_estimate h hG hq' hL, ← sq_eq_zero_iff, sq_distance_eq_integral hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL h,
    integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.exists_adjoin_coeffs_of_valuation_cover (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : siegel_uniformization_1 L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : characteristic_locus → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.equivariant_filtration_assignment_of_approx.eqv.comp (uniform_fibers_of_equiv _)
  have d := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) 0
  obtain ⟨σ, rfl⟩ := (uniformization_of_reduction_ne_zero d).conj hL
  refine (eqv σ _ (uniformization_of_reduction_ne_zero d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.equivariant_filtration_assignment_of_approx.eqv σ _ (uniformization_of_reduction_ne_zero d)))
  have hβ : admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (is_unit_iff_reduction_ne_zero _).1 β.isUnit
  have d' : reduce_finsupp_mod_prime ((β : ZMod (p ^ (j + 1))) • exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) ≠ 0 := by
    rw [reduce_finsupp_smul_1]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := exists_fiber_lift d'
  have form : even_coordinate_form (exists_fraction_of_adjoin_eq g 0) = β.mulLeft ∘ even_coordinate_form (exists_fraction_of_adjoin_eq 1 0) := by rw [hg]; exact gram_form_smul _ _ _
  have theta : reindexed_weighted_element W even_embedding g (Finsupp.single 0 (ϱ : ℝ)) = reindexed_weighted_element W even_embedding (1 : fib_100 p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [normalized_log_height_bound, normalized_log_height_bound, form]
    exact congrArg _ (valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (exists_fraction_of_adjoin_eq g 0) = O.G' (exists_fraction_of_adjoin_eq 1 0) := by
    rw [G', form]
    exact congrArg O.transfer_invariant_valuation_predicate ((hG.lifted_filtration_properties h j.le_succ).2.2.2.1 β _ (uniformization_of_reduction_ne_zero d))
  beta_reduce
  rw [← form]
  refine O.valuation_transfer_injective h hG ((hq.lift_single_coordinate_1 h hG g 0).congr h hG theta).pow_mul_mem_of_span_mul_le (hq.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le ?_
  rw [hq.transfer_even_coordinate_form h hG (reduce_fiber_coordinate_ne_zero g 0), hq.transfer_even_coordinate_form h hG d, unit, hg, reduce_finsupp_smul_1, O.Z.invariant_under_nonzero_smul hq.frame_vanishing_and_independence hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  frame_vanishing_and_independence := hq.frame_vanishing_and_independence.smul c
  equivariant_filtration_assignment_of_approx := ⟨hq.equivariant_filtration_assignment_of_approx.eqv.smul c, fun E hE => (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  up_pairing_eq L hL := by rw [bilinear_form_smul_left, hq.up_pairing_eq L hL, NNReal.coe_mul, mul_assoc]
  transfer_invariant_valuation_predicate := by rw [O.map_nnreal_smul_1, hq.transfer_invariant_valuation_predicate, smul_metric_cone_box, mul_smul, O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence c (by simp)]
  mab_100 L hL := by rw [coefficient_bound_smul hq.frame_vanishing_and_independence hL, SquareCornerBounds, weighted_pairing_smul, hq.mab_100 L hL, mul_zero]
private theorem Lift.square_bounds_translate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L} (hL : siegel_uniformization_1 L) :
    SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L ⊞₂ q' L) (coefficient_bound_of_algebraic_independence D η l j (ϱ + h_loc_11591) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.exists_filtered_generators
  obtain ⟨adj_100, -, -, local_derivation_defect_le, -⟩ := compatible_pair_and_cone_bounds (D := D) hL hB
  rw [total_degree_add_le_of_le hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL]
  exact (bilinear_le_of_corner_bounds adj_100 (local_derivation_defect_le _ (measurable_bounded_transform hq.frame_vanishing_and_independence)) (local_derivation_defect_le _ (measurable_bounded_transform hq'.frame_vanishing_and_independence)) (hq.mab_100 L hL)
    (hq'.mab_100 L hL)).2 (by rw [hq.independent_sum_matrix_estimate h hG hq' hL, ← coefficient_bound_of_algebraic_independence, ← coefficient_bound_of_algebraic_independence, pairing_same_level h hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') : O.Lift (ϱ + h_loc_11591) (γ + γ') fun E => q E ⊞₂ q' E := by
  have frame_vanishing_and_independence := hq.frame_vanishing_and_independence.add hq'.frame_vanishing_and_independence
  have eqv := hq.equivariant_filtration_assignment_of_approx.eqv.box hq'.equivariant_filtration_assignment_of_approx.eqv
  have preserved_under_nonneg_shift : ∀ L, siegel_uniformization_1 L → mem_polar_cone_1 (q L ⊞₂ q' L) := fun L hL => by
    simpa using (SquareCornerBounds.admissible_ray_of_local_bounds hL (by have := h.meromorphic_data; omega) (measurable_bounded_transform frame_vanishing_and_independence) (hq.square_bounds_translate h hG hq' hL)).1 0
  have d := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) 0
  have transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate (q (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0)) ⊞₂ q' (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0))) =
      (ϱ + h_loc_11591) • O.G' (exists_fraction_of_adjoin_eq 1 0) ⊞₂ O.Z.F (γ + γ') (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)) := by
    rw [O.transfer_add_1 h hG (hq.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le (hq'.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le, hq.transfer_even_coordinate_form h hG d, hq'.transfer_even_coordinate_form h hG d,
      (O.orthogonal_sum_pairing_expansion h hG (O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence d) (O.tensor_subspace_of_ne_zero h hG 1 hq'.frame_vanishing_and_independence d) _ _).2,
      O.Z.configuration_add_eq_union hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence d]
  refine ⟨frame_vanishing_and_independence, ⟨eqv, preserved_under_nonneg_shift⟩, fun E E' hE => ?_, fun L hL => ?_, reduce_lie_equation (p := p) (j := j) 0 ▸ transfer_invariant_valuation_predicate,
    fun L hL => hq.square_bounds_translate h hG hq' hL⟩
  ·
    have split : ∀ L, siegel_uniformization_1 (exi_114 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + h_loc_11591) • witt_lift_matrix_condition W E' =
        (q L ⊞₂ ϱ • witt_lift_matrix_condition W E') ⊞₂ (q' L ⊞₂ h_loc_11591 • witt_lift_matrix_condition W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, bou_100 E' (c • witt_lift_matrix_condition W E') := fun c => (box_cone_and_is_closed_of_bounded_parameters E').1.smul c _ (bounded_parameter_set_of_loc hL.snd.1)
      rw [(polar_cone_of_indep hL.alg_100 (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift L hL.exists_level_three_translate) (hq'.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift L hL.exists_level_three_translate) (preserved_under_nonneg_shift L hL.exists_level_three_translate) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.exists_level_three_translate)
        (hq'.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hL.exists_level_three_translate) (fix ϱ) (fix h_loc_11591)).2.2, smul_add_smul_same]
    exact (split _ (hE.siegel_uniformization_add_right_function id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.lift_single_coordinate_1 h hG 1 0).box h hG (hq'.lift_single_coordinate_1 h hG 1 0)).pow_mul_mem_of_span_mul_le
    have prod := (O.orthogonal_sum_pairing_expansion h hG (O.tensor_subspace_of_ne_zero h hG 1 frame_vanishing_and_independence d) (O.tensor_subspace_box_cone h hG 1).zero (ϱ + h_loc_11591) 1).1
    rw [eqv.independent_sum_matrix_estimate (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx.eqv (uniformization_of_reduction_ne_zero d) hL, ← O.transfer_preserves_pairing h hG mem (single_weight_up h hG 1 0).pow_mul_mem_of_span_mul_le, transfer_invariant_valuation_predicate]
    simpa using prod
theorem exists_lift_of_mean_square_convergence {h_loc_3605 : ℕ → ℝ → ℝ≥0} {qs : ℕ → ReductionCompatible W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_loc_3605 n) (qs n))
    (hγ : measurable_bounded_on_fundamental_interval p γ) (e : Tendsto (fun n => ∫ μ, ((h_loc_3605 n μ : ℝ) - γ μ) ^ 2 ∂rea_101 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have degree_eq_sum_of_support_subset : ∀ L, siegel_uniformization_1 L → Tendsto (fun n => coefficient_bound_of_algebraic_independence D η l j ϱ (h_loc_3605 n) L) atTop (𝓝 (coefficient_bound_of_algebraic_independence D η l j ϱ γ L)) :=
    fun L hL => tendsto_of_dist_sq_tendsto_zero e fun n => sq_distance_eq_integral (hq n).frame_vanishing_and_independence hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : ReductionCompatible W (j + 1), ∀ L, siegel_uniformization_1 L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (degree_eq_sum_of_support_subset L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).galois_family_estimate h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).equivariant_filtration_assignment_of_approx.eqv g E hE] using lim _ (hE.prime_power_lift_condition_reindex g)
  · exact is_closed_polar_cone.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE)
  · refine tendsto_nhds_unique (tendsto_cone_add (lim _ (hE.siegel_uniformization_add_right_function id).exists_level_three_translate) tendsto_const_nhds) ?_
    exact (tendsto_cone_add (lim E hE.exists_level_three_translate) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (tendsto_bilinear_form_1 (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).up_pairing_eq L hL).symm
  · refine tendsto_nhds_unique (((adjoint_nonexpansive O.T.transfer_invariant_valuation_predicate).continuous.tendsto _).comp (lim _ (lie_equations_uniformization 0))) ?_
    refine (tendsto_cone_add tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n => ?_)).congr fun n => (hq n).transfer_invariant_valuation_predicate.symm
    rw [O.Z.dist_sq_eq_integral_sq_sub_1 (hq n).frame_vanishing_and_independence hγ (by simp), O.exists_computable_theta_level h hG]
  · exact square_corner_bounds_limit (lim L hL) (degree_eq_sum_of_support_subset L hL) fun n => (hq n).mab_100 L hL
theorem Lift.paired_integrals_eq_diagonal (hq : O.Lift ϱ γ q) {L} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W L) (q L) = ϱ * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ : ℝ) ∂rea_101 p := by
  have d := reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) 0
  have up := hG.lifted_filtration_properties h j.le_succ
  have is := even_embedding_coordinate_form (1 : fib_100 p j) 0
  have low : ∀ u ∈ local_model_submodule_2 G 1, ϱ * matrix_family_bilinear_form u (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0))) +
      matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.Z.F γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0))) ≤ matrix_family_bilinear_form u (q (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0))) := fun u hu => by
    rw [← O.transfer_preserves_pairing h hG hu (hq.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le, ← O.transfer_preserves_pairing h hG hu (single_weight_up h hG 1 0).pow_mul_mem_of_span_mul_le, hq.transfer_even_coordinate_form h hG d,
      ← matrix_family_bilinear_form_smul_right]
    exact pairing_box_add_of_opposite _ _ _
  have top := low _ (even_coordinate_valuation_condition h hG 1 0).pow_mul_mem_of_span_mul_le
  have neg := low _ (even_embedding_counterexample_bound (W := W) (1 : fib_100 p j) 0 ▸ (fiber_weight_even_embedding h hG 1 _).pow_mul_mem_of_span_mul_le)
  have adj_100 := (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) 0).adj_100 (W := W)
  have local_derivation_defect_le := (adj_100.filtration_split_iff _).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series ((up.1.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero d)).on is.ge))
  have le := adj_100.bilinear_le_adjoint_transform (q (even_coordinate_form (exists_fraction_of_adjoin_eq 1 0)))
  obtain ⟨m₁, m₂⟩ := O.paired_integrals_eq_diagonal h hG hq.frame_vanishing_and_independence 1 0 0
  have mG := up.2.2.2.2.1 _ (uniformization_of_reduction_ne_zero d)
  rw [ite_eq_left rfl, O.exists_computable_theta_level h hG] at m₁ m₂
  rw [is.top] at m₁ local_derivation_defect_le le
  rw [matrix_family_pairing_comm (G.up _ _), matrix_family_pairing_comm (G.up _ _), mG] at local_derivation_defect_le
  rw [matrix_family_pairing_comm (q _), matrix_family_pairing_comm (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right local_derivation_defect_le] at neg
  rw [valuation_assignment_equivariant.independent_sum_matrix_estimate hq.equivariant_filtration_assignment_of_approx.eqv (uniformization_of_reduction_ne_zero d) hL]
  linarith
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis
