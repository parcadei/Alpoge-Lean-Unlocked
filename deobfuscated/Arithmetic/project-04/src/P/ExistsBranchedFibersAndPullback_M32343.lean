module

public import P.ExistsPrimeLinearModel_M88106
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 PrimeLinearIndependence_1 PrimeMeasureIndependence
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

section h_arg_5907
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.integrable_comp_measurable (hγ : measurable_bounded_on_fundamental_interval p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem measurable_bounded_on_fundamental_interval.integral_sq_sub_eq (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p a → measurable_bounded_on_fundamental_interval p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable_comp_measurable hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end h_arg_5907

namespace NormalizedActionData
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
theorem map_eq_zero_of_condition {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.map_smul_of_ne_zero (measurable_bounded_on_fundamental_interval.const 0) 0 hd
include hγ hγ'
theorem dist_sq_eq_integral_sq_sub_1 {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_sq_sub_eq B.measure_compl_ico_eq_zero hγ', dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, B.bilinear_form_eq_integral_mul hγ hγ hd, B.bilinear_form_eq_integral_mul hγ' hγ' hd,
    B.bilinear_form_eq_integral_mul hγ hγ' hd]
private theorem bilinear_add_of_vanishing {d d' : finite_coordinate_space p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : etale_chart_condition p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.configuration_add_eq_union hγ hγ' ne']
  refine (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (B.adj_100 hγ' hφ h₁) ?_ ?_).symm
  · rw [MetricCone.HomogeneousEliminationData, B.bilinear_eq_zero_of_linear_independent hγ hγ' hd, B.pairing_zero_of_chart_vanishes hγ hγ' hφ ne h₀, add_zero]
  · rw [MetricCone.HomogeneousEliminationData, B.bilinear_form_eq_integral_mul hγ hγ' ne', B.theta_pairing_eq_ite hγ hγ' hφ h₁, add_neg_cancel]
end NormalizedActionData

theorem PrimeMeasureIndependence.finite_coordinate_shear (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : finite_coordinate_space p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem NormalizedActionData.normalized_action_compare {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.fg_adjoin_and_is_transcendence_basis hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finite_coordinate_space p), Finsupp.single 1 1] := linear_independent_single_pair zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : finite_coordinate_space p), Finsupp.single 1 1] := by
    simpa using finite_coordinate_shear (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.measure_compl_ico_eq_zero] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, etale_chart_condition p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.functional_congr hγ' (hγ.add hδ) split (by simp), B.bilinear_add_of_vanishing hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.bilinear_add_of_vanishing hγ hδ i₀ (fin 0) (by simp) (by simp), B.add_independent_shear_invariant hγ i₀]

namespace PrimeLinearModel
variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {g : fib_100 p j}
def tensor_subspace_condition (g : fib_100 p j) (y : O.T.N.F) : Prop :=
  ∀ i, MetricCone.HomogeneousEliminationData (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) y ∧ matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) y = 0
omit [W.IsDense] in
theorem map_nnreal_smul_1 (c : ℝ≥0) (u : W.M.F) : O.transfer_invariant_valuation_predicate (c • u) = c • O.transfer_invariant_valuation_predicate u := O.T.map_nnreal_smul_1 c u
include h hG
section local_model_submodule_2
variable {u u' : W.M.F} (hu : u ∈ local_model_submodule_2 G g) (hu' : u' ∈ local_model_submodule_2 G g)
include hu hu'
theorem transfer_add_1 : O.transfer_invariant_valuation_predicate (u ⊞₂ u') = O.transfer_invariant_valuation_predicate u ⊞₂ O.transfer_invariant_valuation_predicate u' := (fiber_map_dist_and_add h hG O.T hu hu').2.1
theorem transfer_preserves_pairing : matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') = matrix_family_bilinear_form u u' := (fiber_map_dist_and_add h hG O.T hu hu').2.2
theorem orthogonal_distance_preservation : dist (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') = dist u u' := (fiber_map_dist_and_add h hG O.T hu hu').1
theorem valuation_transfer_injective (e : O.transfer_invariant_valuation_predicate u = O.transfer_invariant_valuation_predicate u') : u = u' := by
  rw [← dist_eq_zero, ← O.orthogonal_distance_preservation h hG hu hu', e, dist_self]
end local_model_submodule_2

omit O in
theorem bilinear_form_up_self {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    matrix_family_bilinear_form (G.up (j + 1) L) (G.up (j + 1) L) = j * det_scaled_evaluations_eq_smul η := by
  rw [pairing_self_eq_norm_sq, hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))]
omit O in
theorem single_weight_up (g : fib_100 p j) (i : ℕ) : fiber_weight_condition_1 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  have up := hG.lifted_filtration_properties h j.le_succ
  fiber_single_of_pairing_eq h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using bilinear_form_up_self h hG hL
omit O in
theorem even_coordinate_valuation_condition (g : fib_100 p j) (i : ℕ) : fiber_weight_condition_1 G g (Finsupp.single i (1 : ℝ≥0)) (witt_lift_matrix_condition W (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) :=
  fiber_single_of_pairing_eq h hG g i valuation_assignment_equivariant (by simpa using valuation_matrix_le_self) fun L hL => by
    simpa using (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 L hL
theorem invariant_coordinate_pairing (g : fib_100 p j) (i : ℕ) : matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.G' (exists_fraction_of_adjoin_eq g i)) = j * det_scaled_evaluations_eq_smul η := by
  rw [O.transfer_preserves_pairing h hG (single_weight_up h hG g i).pow_mul_mem_of_span_mul_le (single_weight_up h hG g i).pow_mul_mem_of_span_mul_le, bilinear_form_up_self h hG (even_coordinate_uniformization g i)]

theorem tensor_subspace_of_ne_zero (g : fib_100 p j) {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {d} (hd : d ≠ 0) : O.tensor_subspace_condition g (O.Z.F γ d) := fun i =>
  ⟨((O.fiber_compatibility_and_weight h hG g i).1.filtration_split_iff _).1 (O.weighted_matrix_condition_and_pairing_zero h hG hγ g i hd).1,
    ((O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g i)).frame_vanishing_and_independence hγ).1 d hd⟩
theorem tensor_subspace_box_cone (g : fib_100 p j) : BoxCone {y | O.tensor_subspace_condition g y} where
  zero i := ⟨vanishes_iff_of_homogeneous_elimination _ _, bilinear_form_zero_right _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [matrix_family_bilinear_form_smul_right, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨MetricCone.HomogeneousEliminationData.box (O.fiber_compatibility_and_weight h hG g i).1 (hx i).1 (hy i).1, by
    rw [MetricCone.HomogeneousEliminationData.pairing_add_of_complementary (O.fiber_compatibility_and_weight h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem tensor_subspace_pairing_expansion {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b • O.G' (exists_fraction_of_adjoin_eq g 1)
    let x' := a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b' • O.G' (exists_fraction_of_adjoin_eq g 1)
    matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (dist_add_le_on_compact (additive_pairing_cone_pair _ _).box_cone_generated (O.tensor_subspace_box_cone h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨adj_100, off⟩ := O.fiber_compatibility_and_weight h hG g 1
  have local_derivation_defect_le := (adj_100.filtration_split_iff _).1 (off _ ((hG.lifted_filtration_properties h j.le_succ).1.eqv.even_coordinate_polynomial_criterion g one_ne_zero)).1
  rw [matrix_family_pairing_comm, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 adj_100 b) ((MetricCone.HomogeneousEliminationData.smul local_derivation_defect_le a).bilinear_rat_smul_left b) ((hy 1).1.bilinear_rat_smul_left b),
    matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm y, matrix_family_pairing_comm y, (hy 0).2, (hy 1).2]
  simp
theorem orthogonal_sum_pairing_expansion {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a a' : ℝ≥0) :
    matrix_family_bilinear_form (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) (a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y') = a * a' * (j * det_scaled_evaluations_eq_smul η) + matrix_family_bilinear_form y y' ∧
    (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) ⊞₂ (a' • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y') = (a + a') • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [bilinear_form_smul_invariant, O.invariant_coordinate_pairing h hG, smul_add_smul_same] using O.tensor_subspace_pairing_expansion h hG hy hy' a 0 a' 0
theorem tensor_subspace_add {y y' : O.T.N.F} (hy : O.tensor_subspace_condition g y) (hy' : O.tensor_subspace_condition g y') (a b : ℝ≥0) :
    (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ y) ⊞₂ (b • O.G' (exists_fraction_of_adjoin_eq g 1) ⊞₂ y') =
      (a • O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ b • O.G' (exists_fraction_of_adjoin_eq g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.tensor_subspace_pairing_expansion h hG hy hy' a 0 0 b).2
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis
