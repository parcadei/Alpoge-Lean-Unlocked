import P.TrdegOfIndependentCoordinatePolynomial_M90680
import P.ContDiffAtComplexLinearApply_M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.ComplexMatrix_1
open has_maximal_galois_displacement
variable {n r : ℕ} {Z Y : CompactChartedSpace (r * n)} {X : CompactChartedSpace n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem exi_145 (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem exists_equivariant_coordinate_algebra (c : AnalyticLocalSection (r * n) Z.M) (c' : Fin r → AnalyticLocalSection n X.M) :
    exists_column_choice_for_det_product (up π ψ) c (mk π c') = fun y => flat_bound_of_surjective_tests fun i => exists_summable_local_majorant (ψ i) c (c' i) y :=
  funext fun y => congrArg flat_bound_of_surjective_tests (funext fun i => congrArg (c' i) (exi_145 π ψ (c.symm y) i))
theorem pow_mul_mem_of_span_mul_le {c' : Fin r → AnalyticLocalSection n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (joint_weight_filtration_mk π c').pow_mul_mem_of_span_mul_le.2 fun i => by rw [exi_145]; exact h i
theorem eval_weighted_scaling {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, analytic_at_point (f i) y) : analytic_at_point (fun y => flat_bound_of_surjective_tests fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (growth_coordinate_locus ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : DifferentialHypotheses) (hp : ProductChartCompatibility X Y π) {F : Z.M → ℂ} (o : DifferentialPointConfiguration (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → AnalyticLocalSection n X.M) c' (W : Fin r → E n → E n) y, analytic_section_compatibility_1 π c c' → (∀ i, ResidueBasisLifts ν (c i) (W i) (π y i)) →
      ResidueBasisLifts ν' c' (fun z => flat_bound_of_surjective_tests fun i => W i (weighted_sum_on_count_fibre z i)) y) (R : chart_differential_compatibility ψ μ ν) : ideal_pair_compatibility (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => flat_bound_of_surjective_tests fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (joint_weight_filtration_mk π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have exists_square_decomposition_of_quartic := h c' _ W' (up π ψ z) (joint_weight_filtration_mk π c') fun i => by rw [exi_145]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, exists_square_decomposition_of_quartic.1, l.2.1, exists_square_decomposition_of_quartic.2.1⟩
  refine ⟨c, _, W, _, l, exists_square_decomposition_of_quartic, ((nondegenerate_matrix_conditions.eventually_eq_of_chart_comp l.2.1 ?_).eventually_nhds.and (eval_weighted_scaling q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [nondegenerate_matrix_conditions.aeval_pi_1 o.1 p] with x a
  have d := ((nondegenerate_matrix_conditions.abs_val_form_le C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, exists_summable_local_majorant (ψ i) c (c' i) = local_property_of_uniform_presentations ℝ i ∘ exists_column_choice_for_det_product (up π ψ) c (mk π c') := fun i => by
    rw [exists_equivariant_coordinate_algebra]; exact funext fun y => (weighted_fibre_sum_recovers_target (fun i => exists_summable_local_majorant (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (exists_summable_local_majorant (ψ i) c (c' i)) (c x) (W (c x)) = weighted_sum_on_count_fibre (fderiv ℝ (exists_column_choice_for_det_product (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((local_property_of_uniform_presentations ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have spe_100 : ∀ i, exists_summable_local_majorant (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [exi_145]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have chart_at_center_eq_self : ∀ y, joint_weight_filtration π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.chart_at_center_eq_self y).1, (hp.chart_at_center_eq_self y).2⟩
  simp only [e2, spe_100]
  rw [nondegenerate_matrix_conditions.place_subalgebra_1 a.2.2.1, (section_linearization_product chart_at_center_eq_self (joint_weight_filtration_mk π c') (fun i => (l' i).1) a.2.2.2).2, specialize_block_matrix]
  simp only [weighted_fibre_sum_recovers_target, (joint_weight_filtration_mk π c').at a.2.2.2]
  conv_lhs => rw [← flat_bound_weighted_fibre_sum (fderiv ℝ (exists_column_choice_for_det_product (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end ProjectiveVarieties_1.centralizes_rational_vector.ComplexMatrix_1

namespace ProjectiveVarieties_1.centralizes_rational_vector
open ComplexMatrix_1 SmoothHypersurfaces_1.centralizes_rational_vector in
theorem list_condition_of_continuity : DifferentialHypotheses → continuous_measure_hypothesis_1 → analytic_extension_hypothesis_1 → analytic_continuity_condition_8 → analytic_growth_condition_1 → analytic_domain_condition_2 → analytic_parameter_condition_2 := fun C _ valuation_bound_polynomial_eval pl mul_vec_mem_valuation_ring mul_mem_both n r m G => by
  obtain ⟨C₀, c1, hC⟩ := mul_mem_both (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a exists_invariant_of_bounded_degree fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := valuation_bound_polynomial_eval n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 power_growth_estimate_of_le_pow using p2
  obtain ⟨F, o, rfl⟩ := mul_vec_mem_valuation_ring (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi exists_invariant_of_bounded_degree.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_invariant_of_bounded_degree.2 z
    refine ⟨c, has_maximal_galois_displacement.mk π c', f, ⟨a1, ((p1 c').2 _ (has_maximal_galois_displacement.joint_weight_filtration_mk π c') fun i => (le_one_sub_inv_mul i).1).1, a2, pow_mul_mem_of_span_mul_le π ψ fun i => (le_one_sub_inv_mul i).2.1⟩, ?_⟩
    rw [exists_equivariant_coordinate_algebra]
    exact ⟨eval_weighted_scaling fun i => (le_one_sub_inv_mul i).2.2, a3, iterate_two_pow_le_ack⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨ComplexMatrix_1.rel C hp o (n1 _) (h i).1, (h i).2.1, power_growth_estimate_of_le_pow _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold exists_bounded_radical_certificate; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end ProjectiveVarieties_1.centralizes_rational_vector
