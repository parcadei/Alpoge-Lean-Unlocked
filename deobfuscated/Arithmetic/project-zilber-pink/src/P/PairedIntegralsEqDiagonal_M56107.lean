module

public import P.Measure_Prime_M72947
public import P.ExistsBranchedFibersAndPullback_M13513

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (projected_distance_le_dist matrix_weight_nonneg weighted_dist_triangle)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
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
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeMeasureIndependence
variable [W.IsDense] {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
  {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L)
include hγ hL
theorem coefficient_bound_smul (c : ℝ≥0) : coefficient_bound_of_algebraic_independence D η l j (c * ϱ) (c • γ) L = c • coefficient_bound_of_algebraic_independence D η l j ϱ γ L := by
  have e : localized_weight_1 η l j (c * ϱ) (c • γ) = c • localized_weight_1 η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, localized_weight_1]; split_ifs <;> simp [mul_add] <;> ring
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, e]; exact (residue_profile_add_smul (measurable_bounded_transform hγ) (fun _ => measurable_bounded_on_fundamental_interval.const 0) c hL).2.1
include hγ'
theorem total_degree_add_le_of_le : coefficient_bound_of_algebraic_independence D η l j (ϱ + h_loc_11591) (γ + γ') L = coefficient_bound_of_algebraic_independence D η l j ϱ γ L ⊞₂ coefficient_bound_of_algebraic_independence D η l j h_loc_11591 γ' L := by
  have e : localized_weight_1 η l j (ϱ + h_loc_11591) (γ + γ') = localized_weight_1 η l j ϱ γ + localized_weight_1 η l j h_loc_11591 γ' := by
    funext i μ; simp only [Pi.add_apply, localized_weight_1]; split_ifs <;> simp [add_mul] <;> ring
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, e]; exact (residue_profile_add_smul (measurable_bounded_transform hγ) (measurable_bounded_transform hγ') 0 hL).1
theorem sq_distance_eq_integral (h : HomogeneousEliminationData p η l) :
    dist (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂rea_101 p := by
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, pairing_same_level h hγ hγ hL, pairing_same_level h hγ' hγ' hL, pairing_same_level h hγ hγ' hL,
    ← (D.multiplicity_eq_commutator_entry even_embedding).trans (D.measure_eq_real_line (by have := h.meromorphic_data; omega)), measurable_bounded_on_fundamental_interval.integral_sq_sub_eq
        (D.B even_embedding).measure_compl_ico_eq_zero hγ hγ']
  ring
end PrimeMeasureIndependence

private theorem integral_sq_sub_eq_zero_of_ae_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem tendsto_bilinear_form_1 (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => matrix_family_bilinear_form (x n) b) atTop (𝓝 (matrix_family_bilinear_form a b)) := by
  exact (((MetricCone.continuous_bilinear_form_1 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_cone_add [Had_100 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => MetricCone.dist_translate_scaled_sum _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem square_corner_bounds_limit {K : Type} [Field K] {M : Fin_101.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, SquareCornerBounds Ξ (x n)
        (y n)) : SquareCornerBounds Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (matrix_weight_nonneg _ _ _)
  linarith [weighted_dist_triangle Ξ a (x n) b, weighted_dist_triangle Ξ (x n) (y n) b, projected_distance_le_dist Ξ a (x n), projected_distance_le_dist Ξ
      (y n) b,
    show weighted_pairing Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L)
private theorem single_one_ne_zero_1 : (Finsupp.single 0 1 : finite_coordinate_space p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem mem_polar_cone_of_coefficient_bound (h : HomogeneousEliminationData p η l) {ϱ γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {x : W.M.F}
    (hx : SquareCornerBounds (invariant_form_matrix W (j + 1) L) x (coefficient_bound_of_algebraic_independence D η l j ϱ γ L)) : mem_polar_cone_1 x := by
  have := (SquareCornerBounds.admissible_ray_of_local_bounds hL (by have := h.meromorphic_data; omega) (measurable_bounded_transform hγ) hx).1 0
  rwa [MetricCone.zero_smul', box_zero_eq_top] at this
end Helpers

namespace PrimeLinearModel
open _root_.Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeLinearIndependence_1 hiding coefficient_bound_smul
open PrimeMeasureIndependence
variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem exists_successor_lift : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨measurable_bounded_on_fundamental_interval.const 0, (hG.lifted_filtration_properties h j.le_succ).1, by simpa using (hG.lifted_filtration_properties h j.le_succ).2.2.1,
    fun L hL => by simp [bilinear_form_up_self h hG hL], by rw [O.Z.map_eq_zero_of_condition single_one_ne_zero_1, box_zero_eq_top, one_smul],
    fun L hL => (hG.square_corner_bounds_succ h hL).2⟩
theorem unit_lift : O.Lift 1 1 (reduction_compatible_succ G) := by
  exact ⟨measurable_bounded_on_fundamental_interval.const 1, hG.filtration_assignment_equivariant h, by simpa using hG.measure_le_matrix_condition h,
      fun L hL => by simp [(hG.exists_compatible_cone_pencil h hL).1],
    by rw [O.exponential_bound_of_coefficient_estimate h hG (reduce_lie_equations_ne_zero 0), reduce_lie_equation, one_smul], fun L hL => (hG.square_corner_bounds_succ h hL).1⟩
variable {O} {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
theorem Lift.transfer_even_coordinate_form (hq : O.Lift ϱ γ q) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    O.transfer_invariant_valuation_predicate (q (even_coordinate_form a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduce_finsupp_mod_prime a) := by
  obtain ⟨g, rfl⟩ := exists_fiber_lift ha
  have e := fun {x : ReductionCompatible W (j + 1)} (hx : Eqv x) => ((O.T.smul_transfer_eq_transfer_smul g _).trans (congrArg O.T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit
    ((fiber_action_eq_lie_smul g _).trans (hx.smul_even_coordinate g (reduce_lie_equations_ne_zero 0))))).symm
  exact (e hq.equivariant_filtration_assignment_of_approx.eqv).trans ((congrArg _ hq.transfer_invariant_valuation_predicate).trans ((map_binary_sum _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((map_cone_smul _ _ _ _).trans
    (congrArg _ (e (hG.lifted_filtration_properties h j.le_succ).1.eqv).symm))
    (by rw [← reduce_lie_equation (j := j) 0]; exact O.map_step_move h hG hq.frame_vanishing_and_independence g (reduce_lie_equations_ne_zero 0)))))
theorem Lift.lift_single_coordinate_1 (hq : O.Lift ϱ γ q) (g : fib_100 p j) (i : ℕ) : fiber_weight_condition_1 G g (Finsupp.single i ϱ) (q (even_coordinate_form
    (exists_fraction_of_adjoin_eq g i))) := by
  exact fiber_single_of_pairing_eq h hG g i hq.equivariant_filtration_assignment_of_approx.eqv hq.le hq.up_pairing_eq
private theorem Lift.pow_mul_mem_of_span_mul_le (hq : O.Lift ϱ γ q) : q (even_coordinate_form (lie_preservation_equations 0)) ∈ local_model_submodule_2 G 1 := by
  simpa only [is_algebraic_of_polynomial_relation] using (hq.lift_single_coordinate_1 h hG 1 0).pow_mul_mem_of_span_mul_le
theorem Lift.independent_sum_matrix_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (q L) (q' L) = ϱ * h_loc_11591 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂rea_101 p := by
  have pl := O.orthogonal_sum_pairing_expansion h hG (O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence single_one_ne_zero_1) (O.tensor_subspace_of_ne_zero h hG 1 hq'.frame_vanishing_and_independence single_one_ne_zero_1) ϱ h_loc_11591
  simp only [is_algebraic_of_polynomial_relation] at pl
  rw [Eqv.independent_sum_matrix_estimate hq.equivariant_filtration_assignment_of_approx.eqv hq'.equivariant_filtration_assignment_of_approx.eqv (lie_equations_uniformization 0) hL, ← O.transfer_preserves_pairing h hG (hq.pow_mul_mem_of_span_mul_le h hG) (hq'.pow_mul_mem_of_span_mul_le h hG),
    hq.transfer_invariant_valuation_predicate, hq'.transfer_invariant_valuation_predicate, pl.1, O.Z.bilinear_form_eq_integral_mul hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence single_one_ne_zero_1, O.exists_computable_theta_level h hG]
theorem Lift.galois_family_estimate (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : siegel_uniformization_1 L) :
    dist (q L) (q' L) = dist (coefficient_bound_of_algebraic_independence D η l j ϱ γ L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, hq.independent_sum_matrix_estimate h hG hq hL, hq'.independent_sum_matrix_estimate h hG hq' hL,
      hq.independent_sum_matrix_estimate h hG hq' hL,
    pairing_same_level h hq.frame_vanishing_and_independence hq.frame_vanishing_and_independence hL, pairing_same_level h hq'.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL, pairing_same_level h hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL]
theorem Lift.plane_interpolation_bound (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[rea_101 p] γ') {L}
    (hL : siegel_uniformization_1 L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.galois_family_estimate h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    sq_distance_eq_integral hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL h, integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.exists_adjoin_coeffs_of_valuation_cover (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : siegel_uniformization_1 L) :
    q (fun ω => β * L ω) = q L := by
  have hd : admissible_ray_of_local_bounds p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [ray_zero_eq_cast]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : weighted_polynomial_submodule_of_lattice_pairs p j := (β : ZMod (p ^ (j + 1))) • lie_preservation_equations 0 with complex_linear_part_basis
  have ha : reduce_finsupp_mod_prime a ≠ 0 := by rw [complex_linear_part_basis, reduce_finsupp_smul_1, reduce_lie_equation]; exact smul_ne_zero hd single_one_ne_zero_1
  have fa : even_coordinate_form a = fun ω => β * even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j) ω := by rw [complex_linear_part_basis]; exact gram_form_smul (ι := even_embedding) _ _
  obtain ⟨g, hg⟩ := exists_fiber_lift ha
  have map_tensor_action_1 : q (even_coordinate_form a) ∈ local_model_submodule_2 G 1 := hg ▸ (fiber_weight_condition_1.congr h hG (hq.lift_single_coordinate_1 h hG g 0) (by
    rw [normalized_log_height_bound, normalized_log_height_bound, hg, is_algebraic_of_polynomial_relation, fa, valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = reindexed_weighted_element W even_embedding 1 (Finsupp.single 0 ϱ))).pow_mul_mem_of_span_mul_le
  obtain ⟨σ, rfl⟩ := siegel_uniformization_1.conj (lie_equations_uniformization (j := j) 0) hL
  rw [← hq.equivariant_filtration_assignment_of_approx.eqv σ _ (lie_equations_uniformization 0), show (fun ω => β.1 * prime_power_lift_condition_reindex σ (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) ω) = prime_power_lift_condition_reindex σ
      (even_coordinate_form a) by
    rw [fa]; rfl, ← hq.equivariant_filtration_assignment_of_approx.eqv σ _ (uniformization_of_reduction_ne_zero ha), O.valuation_transfer_injective h hG map_tensor_action_1 (hq.pow_mul_mem_of_span_mul_le h hG) (by
    rw [hq.transfer_even_coordinate_form h hG ha, hq.transfer_invariant_valuation_predicate, PrimeLinearModel.G', PrimeLinearModel.G', fa,
      (hG.lifted_filtration_properties h j.le_succ).2.2.2.1 β _ (lie_equations_uniformization 0), complex_linear_part_basis, reduce_finsupp_smul_1, reduce_lie_equation,
          O.Z.invariant_under_nonzero_smul hq.frame_vanishing_and_independence hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.frame_vanishing_and_independence.smul c, ⟨hq.equivariant_filtration_assignment_of_approx.eqv.smul c, fun E hE u hu =>
      (bilinear_form_smul_left c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [bilinear_form_smul_left, hq.up_pairing_eq L hL]; push_cast; ring,
    by beta_reduce; rw [O.map_nnreal_smul_1 c, hq.transfer_invariant_valuation_predicate, smul_metric_cone_box, smul_smul, O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence c single_one_ne_zero_1],
    fun L hL => by
      rw [coefficient_bound_smul hq.frame_vanishing_and_independence hL c]
      exact (weighted_pairing_smul _ _ _ c).trans (by rw [(hq.mab_100 L hL : weighted_pairing _ _ _ = 0), mul_zero])⟩
private theorem Lift.square_bounds_translate (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') {L} (hL : siegel_uniformization_1 L) :
    SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L ⊞₂ q' L) (coefficient_bound_of_algebraic_independence D η l j (ϱ + h_loc_11591) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.exists_filtered_generators
  have k := compatible_pair_and_cone_bounds (D := D) hL hB
  rw [total_degree_add_le_of_le hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL]
  exact (bilinear_le_of_corner_bounds k.1 (k.2.2.2.1 _ (measurable_bounded_transform hq.frame_vanishing_and_independence)) (k.2.2.2.1 _
      (measurable_bounded_transform hq'.frame_vanishing_and_independence))
    (hq.mab_100 L hL) (hq'.mab_100 L hL)).2 ((pairing_same_level h hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence hL).trans
        (hq.independent_sum_matrix_estimate h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift h_loc_11591 γ' q') : O.Lift (ϱ + h_loc_11591)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, siegel_uniformization_1 L → mem_polar_cone_1 (q L ⊞₂ q' L) := fun L hL =>
    mem_polar_cone_of_coefficient_bound hL h (hq.frame_vanishing_and_independence.add hq'.frame_vanishing_and_independence) (hq.square_bounds_translate h hG hq' hL)
  have pl := O.orthogonal_sum_pairing_expansion h hG (O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence single_one_ne_zero_1) (O.tensor_subspace_of_ne_zero h hG 1 hq'.frame_vanishing_and_independence single_one_ne_zero_1) ϱ h_loc_11591
  simp only [is_algebraic_of_polynomial_relation] at pl
  refine ⟨hq.frame_vanishing_and_independence.add hq'.frame_vanishing_and_independence, ⟨hq.equivariant_filtration_assignment_of_approx.eqv.box hq'.equivariant_filtration_assignment_of_approx.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.square_bounds_translate h hG hq' hL⟩
  · have hS : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := hE.siegel_uniformization_add_right_function id
    have pr := fun {Z} (int_109 : siegel_uniformization_1 (exi_114 Z E')) => polar_cone_of_indep int_109.alg_100 (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ int_109.exists_level_three_translate)
      (hq'.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ int_109.exists_level_three_translate) (hN _ int_109.exists_level_three_translate) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line int_109.exists_level_three_translate) (hq'.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line int_109.exists_level_three_translate)
      ((valuation_assignment_equivariant.smul ϱ).exists_base_coordinates_of_galois_stable_line hE.snd) ((valuation_assignment_equivariant.smul h_loc_11591).exists_base_coordinates_of_galois_stable_line hE.snd)
    beta_reduce
    rw [← smul_add_smul_same, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.exists_filtered_generators
    have k := compatible_pair_and_cone_bounds (D := D) hL hB
    have u := (bilinear_le_of_corner_bounds k.1 (k.2.2.2.1 _ (measurable_bounded_transform (hq.frame_vanishing_and_independence.add hq'.frame_vanishing_and_independence)))
      (k.2.2.2.1 _ (measurable_bounded_transform (ϱ := 1) (measurable_bounded_on_fundamental_interval.const 0)))
      (hq.square_bounds_translate h hG hq' hL) (hG.square_corner_bounds_succ h hL).2).1.trans_eq
      (pairing_same_level (γ' := 0) h (hq.frame_vanishing_and_independence.add hq'.frame_vanishing_and_independence) (measurable_bounded_on_fundamental_interval.const 0) hL)
    have lo := pairing_box_add_of_opposite (G.up (j + 1) L) (q L) (q' L)
    rw [matrix_family_pairing_comm (G.up _ L) (q L), matrix_family_pairing_comm (G.up _ L) (q' L), matrix_family_pairing_comm (G.up _ L), hq.up_pairing_eq L hL,
      hq'.up_pairing_eq L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.transfer_add_1 h hG (hq.pow_mul_mem_of_span_mul_le h hG) (hq'.pow_mul_mem_of_span_mul_le h hG), hq.transfer_invariant_valuation_predicate, hq'.transfer_invariant_valuation_predicate, pl.2,
        O.Z.configuration_add_eq_union hq.frame_vanishing_and_independence hq'.frame_vanishing_and_independence single_one_ne_zero_1]
theorem exists_lift_of_mean_square_convergence {h_loc_3605 : ℕ → ℝ → ℝ≥0} {qs : ℕ → ReductionCompatible W (j + 1)} (hq : ∀ n, O.Lift ϱ (h_loc_3605 n)
    (qs n))
    (hγ : measurable_bounded_on_fundamental_interval p γ) (e : Tendsto (fun n => ∫ μ, ((h_loc_3605 n μ : ℝ) - γ μ) ^ 2 ∂rea_101 p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : siegel_uniformization_1 L) => tendsto_of_dist_sq_tendsto_zero e fun n => sq_distance_eq_integral (D := D) (ϱ := ϱ)
      (j := j) (hq n).frame_vanishing_and_independence hγ hL h
  have ql := fun {L} (hL : siegel_uniformization_1 L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).galois_family_estimate h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have galois_valuation_estimate := fun {L} (hL : siegel_uniformization_1 L) => square_corner_bounds_limit (ql hL) (dl hL) fun n => (hq n).mab_100 _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => mem_polar_cone_of_coefficient_bound hE h hγ
      (galois_valuation_estimate hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => galois_valuation_estimate hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).equivariant_filtration_assignment_of_approx.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_cone_add (ql (hE.siegel_uniformization_add_right_function id).exists_level_three_translate) tendsto_const_nhds)
      ((tendsto_cone_add (ql hE.exists_level_three_translate) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_bilinear_form_1 (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).up_pairing_eq L hL).symm)
  · exact tendsto_nhds_unique (O.T.transfer_invariant_valuation_predicate.action_map_lipschitz.continuous.tendsto _ |>.comp (ql (lie_equations_uniformization 0)))
      ((tendsto_cone_add tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n => by
        rw [O.Z.dist_sq_eq_integral_sq_sub_1 (hq n).frame_vanishing_and_independence hγ single_one_ne_zero_1, O.exists_computable_theta_level h hG])).congr fun n => (hq n).transfer_invariant_valuation_predicate.symm)
theorem Lift.paired_integrals_eq_diagonal (hq : O.Lift ϱ γ q) {L} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W L) (q L) = ϱ * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (γ μ : ℝ) ∂rea_101 p := by
  have top := (even_embedding_coordinate_form (p := p) (j := j) 1 0).top (W := W)
  have affine_combination_mem_target := (even_coordinate_valuation_condition h hG 1 0).pow_mul_mem_of_span_mul_le
  have index_mem := (fiber_weight_even_embedding h hG 1 (Finsupp.single 0 (-1))).pow_mul_mem_of_span_mul_le
  have mG := (single_weight_up h hG 1 0).pow_mul_mem_of_span_mul_le
  have local_congruence_of_intertwining := O.pairing_singleton_eq_integral h hG hq.frame_vanishing_and_independence 0 0
  rw [even_embedding_counterexample_bound] at index_mem
  simp only [is_algebraic_of_polynomial_relation] at top affine_combination_mem_target mG
  rw [← top] at affine_combination_mem_target
  have o := O.transfer_add_1 h hG index_mem affine_combination_mem_target
  rw [low_term_cancel] at o
  rw [Eqv.independent_sum_matrix_estimate valuation_assignment_equivariant hq.equivariant_filtration_assignment_of_approx.eqv (lie_equations_uniformization 0) hL, ← top, ← O.transfer_preserves_pairing h hG affine_combination_mem_target (hq.pow_mul_mem_of_span_mul_le h hG), hq.transfer_invariant_valuation_predicate,
    MetricCone.HomogeneousEliminationData.pairing_add_of_complementary ((binary_sum_comm _ _).trans (o.symm.trans O.T.transfer_invariant_valuation_predicate.adjoint_difference_zero))
        (MetricCone.HomogeneousEliminationData.smul ?_ ϱ) ?_, matrix_family_bilinear_form_smul_right,
    O.transfer_preserves_pairing h hG affine_combination_mem_target mG, local_congruence_of_intertwining.1, if_pos rfl, top, (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ (lie_equations_uniformization 0),
        O.exists_computable_theta_level h hG]
  · rw [MetricCone.HomogeneousEliminationData, O.transfer_preserves_pairing h hG mG affine_combination_mem_target, O.transfer_preserves_pairing h hG mG index_mem, add_comm]
    exact elimination_data_of_generators (((hG.lifted_filtration_properties h j.le_succ).1.eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization 0)).on (le_of_eq
        (even_embedding_coordinate_form 1 0).symm))
  · rw [MetricCone.HomogeneousEliminationData, matrix_family_pairing_comm, matrix_family_pairing_comm _ (O.transfer_invariant_valuation_predicate _), local_congruence_of_intertwining.1, local_congruence_of_intertwining.2, add_neg_cancel]
end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
