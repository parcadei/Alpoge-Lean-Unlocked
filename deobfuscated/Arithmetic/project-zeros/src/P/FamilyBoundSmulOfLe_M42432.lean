module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.MatrixFactorZero_M50049
import P.UniformizationRowSum_M79874
import P.HomogeneousFormBound_M62594
import P.DistTranslateScaledSum_M08575
import P.InvFunApplyProjectiveLift_M51185
import P.PrimePowPos_M23016
import P.AdjointRelationOfTraceSqEq_M88747
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.ExistsColumnChoiceForDetProduct_M70893
import P.SiegelUniformizationCompEquiv_M13429
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.MeasurablePrimeCones
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem nonnegative_bound_of_counting (hf : SupportedCountingFunction p n ϖ f) : com_125.nonnegative_function_family_bound n (algebraic_independent_of_adjoin_eq_top f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold algebraic_independent_of_adjoin_eq_top
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold algebraic_independent_of_adjoin_eq_top
    split_ifs <;> simp
  · unfold algebraic_independent_of_adjoin_eq_top
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [algebraic_independent_of_adjoin_eq_top, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem family_bound_smul_of_le {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem smul_sign_order_apply {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • sign_order_data_of_coefficients c f) i = (t * (c i : ℝ≥0)) • algebraic_independent_of_adjoin_eq_top f := by
  funext j μ
  simp [sign_order_data_of_coefficients, nsmul_eq_mul, mul_assoc]

private theorem sign_order_smul_data (hf : SupportedCountingFunction p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    sign_order_condition_1 n (t • sign_order_data_of_coefficients c f) := fun i => by
  rw [smul_sign_order_apply]
  exact family_bound_smul_of_le (nonnegative_bound_of_counting hf) _

private theorem residue_comparison_rescale {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • sign_order_data_of_coefficients c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [smul_sign_order_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold algebraic_independent_of_adjoin_eq_top
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem diagonal_pairing_smul (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    com_125.Cone.paired_integrals_eq_diagonal p n (t • a) = t * com_125.Cone.paired_integrals_eq_diagonal p n a := by
  unfold com_125.Cone.paired_integrals_eq_diagonal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold prime_profile_value com_125.mat_100
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ ima_100 p <;> simp [h]

private theorem cone_diagonal_pairing {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    sign_weight p n (t • sign_order_data_of_coefficients c f) = t * (∑ i, (c i : ℝ)) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) := by
  unfold sign_weight
  simp only [smul_sign_order_apply, diagonal_pairing_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem twice_sum_fin_sub (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def residue_shift_equiv_1 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := exists_unique_power_series_lift s x
  invFun x := exists_unique_power_series_lift (-s) x
  left_inv x := by simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, neg_add_cancel, matrix_factor_zero, Matrix.one_mulVec]
  right_inv x := by simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, add_neg_cancel, matrix_factor_zero, Matrix.one_mulVec]

private theorem valuation_pairing_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E) (witt_lift_matrix_condition W E) = ∑ α, com_125.Cone.paired_integrals_eq_diagonal p n (A α) := by
  classical
  have h_loc_10509 : ∀ α, siegel_uniformization_1 fun ω => E ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).1 hE).1 α
  have h_loc_18213 : ∀ α, observable_relation (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_loc_18941 : ∀ α, matrix_family_bilinear_form (witt_lift_matrix_condition W E) (com_125.sum_filtration_increments S n (A α) fun ω => E ω α) = com_125.Cone.paired_integrals_eq_diagonal p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := com_125.Cone.trace_observable_equivalence hE (h_loc_10509 α) (h_loc_18213 α)
    rw [valuation_matrix_eq_of_same_fibers h₂ h₁]
    exact com_125.Cone.filtration_pairing_eq_diagonal S (hA α) (h_loc_10509 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, bou_100 E (com_125.sum_filtration_increments S n (A α) fun ω => E ω α) :=
    fun α _ => ((com_125.Cone.equivariant_sum_filtration_increments S (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)).mono (h_loc_18213 α)
  have h := (com_125.Cone.bilinear_form_list_fold hE (fun α => com_125.sum_filtration_increments S n (A α) fun ω => E ω α) _ hfix).2
  rw [matrix_family_pairing_comm]
  show matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => com_125.sum_filtration_increments S n (A α) fun ω => E ω α) = _
  rw [prime_power_fiber_scaling_finset_sum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_loc_18941 α

private theorem bounded_optional_residue_weight_1 {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) {Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (u : marked_geometric_fiber) : bou_100 Z (optional_residue_weight S n a Z u) := by
  cases u with
  | none => exact com_125.Cone.bounded_parameter_of_uniform S (fun i => ha _) int_109
  | some w =>
    exact (com_125.Cone.bounded_parameter_of_uniform S ha (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)).mono fun ω ω' h => by simp only [h]

private theorem optional_residue_pairing_eq_sign_weight {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) {Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (u : marked_geometric_fiber) : matrix_family_bilinear_form (optional_residue_weight S n a Z u) (witt_lift_matrix_condition W Z) = sign_weight p n a := by
  cases u with
  | none =>
    show matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) Z) (witt_lift_matrix_condition W Z) = _
    rw [valuation_pairing_eq_sum S (A := a ∘ Fin.rev) (fun i => ha _) int_109, sign_weight]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (Z ω)) (witt_lift_matrix_condition W Z) = _
    have hF : witt_lift_matrix_condition W Z = witt_lift_matrix_condition W fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (Z ω) :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => (residue_shift_equiv_1 (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, valuation_pairing_eq_sum S ha (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _), sign_weight]

private theorem real_place_valuation_pairing {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (int_109 : siegel_uniformization_1 Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, bou_100 Z (z v)) (s : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (real_place_factor p N z s) (witt_lift_matrix_condition W Z) = ∑ v ∈ N, matrix_family_bilinear_form (z v) (witt_lift_matrix_condition W Z) := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators int_109
  have pri_108 : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition W Z) (B.exi_106 W) := by
    rw [← hB.top]
    exact FilteredNilpotentGenerators.adj_100 B
  have h_le_267 : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W Z) (B.exi_106 W) (z v) := fun v wed_100 => by
    rw [← hB.top]
    exact FilteredNilpotentGenerators.weighted_condition_of_power_series ((hz v wed_100).on (le_of_eq hB.symm))
  have to_homogeneous_elimination_data : ∀ v ∈ N, HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) (z v) := fun v wed_100 =>
    (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination pri_108).1 (h_le_267 v wed_100)
  have hlo_133 : HomogeneousEliminationData (witt_lift_matrix_condition W Z) (B.exi_106 W) (real_place_factor p N z s) := IntegrablePrimeWeights.homogeneous_elimination_real_place N s pri_108 to_homogeneous_elimination_data
  have e₀ := (Mri_100.compatible_ring_filtrations.filtration_split_iff pri_108 _).1 ((Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination pri_108).2 hlo_133)
  have e₁ : ∀ v ∈ N, matrix_family_bilinear_form (z v) (witt_lift_matrix_condition W Z) + matrix_family_bilinear_form (z v) (B.exi_106 W) = 0 := fun v wed_100 =>
    (Mri_100.compatible_ring_filtrations.filtration_split_iff pri_108 _).1 (h_le_267 v wed_100)
  have h₁ := IntegrablePrimeWeights.sum_pairing_le_place_factor N (z := z) s (witt_lift_matrix_condition W Z)
  have h₂ := IntegrablePrimeWeights.sum_pairing_le_place_factor N (z := z) s (B.exi_106 W)
  have hs : ∑ v ∈ N, matrix_family_bilinear_form (z v) (B.exi_106 W) = -∑ v ∈ N, matrix_family_bilinear_form (z v) (witt_lift_matrix_condition W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v wed_100 => by linarith [e₁ v wed_100]
  linarith

private theorem bounded_projective_combination {Γ Δ : Type} [Fintype Δ] {T : characteristic_locus → Δ} (hT : siegel_uniformization_1 T) {X : characteristic_locus → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, bou_100 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => y v ⊞₂ a v • witt_lift_matrix_condition W T) s = real_place_factor p N y s ⊞₂ (∑ v ∈ N, a v) • witt_lift_matrix_condition W T := by
  obtain ⟨B, hB, hoff⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) (y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := by
    intro v wed_100
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective w]
    exact FilteredNilpotentGenerators.local_affine_relation ((hy w hw).exists_common_exceptional_integer hoff)
  have h := finite_modification_add_smul p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => y (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (FilteredNilpotentGenerators.adj_100 B) hk
    (fun v => a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
  have hsum : ∑ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective w]
  rw [hsum] at h
  exact h

private theorem optional_residue_weight_congr {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) {ϱ : ℝ≥0} (h_loc_1054 : ∀ i, ∀ μ ∈ ima_100 p, a i 0 μ ≤ ϱ)
    {E E' : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) (u : marked_geometric_fiber) :
    optional_residue_weight S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • witt_lift_matrix_condition W E' = optional_residue_weight S n a E u ⊞₂ ϱ • witt_lift_matrix_condition W E' := by
  cases u with
  | none => exact com_125.Cone.family_le_scaled_matrix S (fun i => ha _) (fun i μ hμ => h_loc_1054 _ μ hμ) E E' hE
  | some w =>
    have hU : siegel_uniformization_1 (exi_114 (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω)) fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω)) :=
      PrimeAverages.uniformization_comp hE (uniform_fibers_of_equiv (residue_shift_equiv_1 (q := q) (w : ZMod (p ^ n))))
        (uniform_fibers_of_equiv (residue_shift_equiv_1 (q := q) (w : ZMod (p ^ n))))
    have hL := com_125.Cone.family_le_scaled_matrix S ha h_loc_1054 _ _ hU
    have hF : witt_lift_matrix_condition W (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω)) = witt_lift_matrix_condition W E' :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (residue_shift_equiv_1 (q := q) (w : ZMod (p ^ n))).injective h
    have log_height_add_le_of_finrank_le : (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω) + exists_unique_power_series_lift (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • witt_lift_matrix_condition W E' =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • witt_lift_matrix_condition W E'
    rw [log_height_add_le_of_finrank_le, ← hF]
    exact hL

private theorem optional_residue_weight_reindex {q : ℕ} {a : SignOrderData q} (ha : sign_order_condition_1 n a) (g : residue_coordinate_space) {E : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) (u : marked_geometric_fiber) : g • optional_residue_weight S n a E u = optional_residue_weight S n a (prime_power_lift_condition_reindex g E) u := by
  cases u with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds S (fun i => ha _)).eqv g E hE
  | some w => exact (com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul hE _)

private theorem neg_two_image_ne_infty : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ∧
    marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none ∧ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem marked_fiber_sum_eq {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ projective_residue_finset p, φ v = φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) + φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) + φ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := neg_two_image_ne_infty (p := p)
  unfold projective_residue_finset
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem theta_triple_special_values {q : ℕ} (t₁ t₂ t₃ : SignOrderData q) (Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)) :
    theta_triple_profile S n t₁ t₂ t₃ Z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-1))) = optional_residue_weight S n t₁ Z (some (-1)) ∧
    theta_triple_profile S n t₁ t₂ t₃ Z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (-2))) = optional_residue_weight S n t₂ Z (some (-2)) ∧
    theta_triple_profile S n t₁ t₂ t₃ Z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none) = optional_residue_weight S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := neg_two_image_ne_infty (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold theta_triple_profile
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem bounded_theta_triple_profile {q : ℕ} {t₁ t₂ t₃ : SignOrderData q} (h₁ : sign_order_condition_1 n t₁) (h₂ : sign_order_condition_1 n t₂) (h₃ : sign_order_condition_1 n t₃)
    {Z : characteristic_locus → Fin (q + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (v : OnePoint (ZMod p)) :
    bou_100 Z (theta_triple_profile S n t₁ t₂ t₃ Z v) := by
  unfold theta_triple_profile
  split_ifs
  · exact bounded_optional_residue_weight_1 S h₃ int_109 _
  · exact bounded_optional_residue_weight_1 S h₂ int_109 _
  · exact bounded_optional_residue_weight_1 S h₁ int_109 _

theorem congruent_factor_pairing (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    matrix_family_bilinear_form (exists_congruent_factor S n ϖ r 0 f Z) (witt_lift_matrix_condition W Z) = 5 * r * (r + 1) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f) := by
  have hT₁ := sign_order_smul_data hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := sign_order_smul_data hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold exists_congruent_factor
  rw [bilinear_form_smul_left, real_place_valuation_pairing int_109 _ _ (fun v _ => bounded_theta_triple_profile S hT₁ hT₁ hT₃ int_109 v), marked_fiber_sum_eq]
  obtain ⟨e₁, e₂, e₃⟩ := theta_triple_special_values S (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, optional_residue_pairing_eq_sign_weight S hT₁ int_109, optional_residue_pairing_eq_sign_weight S hT₁ int_109, optional_residue_pairing_eq_sign_weight S hT₃ int_109, cone_diagonal_pairing, cone_diagonal_pairing]
  have hs := twice_sum_fin_sub r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * com_125.Cone.paired_integrals_eq_diagonal p n (algebraic_independent_of_adjoin_eq_top f)) * hinv

theorem congruent_factor_equiv (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f) :
    Eqv (exists_congruent_factor S n ϖ m k f) := by
  intro g E hE
  have hT₁ := sign_order_smul_data hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := sign_order_smul_data hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold exists_congruent_factor
  rw [smul_comm g ϖ⁻¹, smul_real_place_factor]
  refine congrArg (fun z => ϖ⁻¹ • real_place_factor p (projective_residue_finset p) z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))) (funext fun v => ?_)
  unfold theta_triple_profile
  split_ifs
  · exact optional_residue_weight_reindex S hT₃ g hE _
  · exact optional_residue_weight_reindex S hT₁ g hE _
  · exact optional_residue_weight_reindex S hT₁ g hE _

theorem congruent_factor_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : SupportedCountingFunction p n ϖ f) :
    observable_family_close 0 (exists_congruent_factor S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W Z := by
  classical
  intro E E' hE
  have hT₁ := sign_order_smul_data hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := sign_order_smul_data hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ ima_100 p, (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => residue_comparison_rescale _ _ (fun i => by omega) ϖ i μ
  have h_mem_2249 : ∀ i, ∀ μ ∈ ima_100 p, (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => residue_comparison_rescale _ _ (fun i => by omega) ϖ i μ
  have hS : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := PrimeAverages.uniformization_add_left hE
  have hT : siegel_uniformization_1 E' := FiniteMeasureModels.uniformization_right hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (FiniteAverages.indep_of_joint_uniformization hS).symm
  have hi₀ : Indep E' E := (FiniteAverages.indep_of_joint_uniformization hE).symm
  have hu₁ : siegel_uniformization_1 fun ω => E ω + E' ω := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hS
  have h_mem_1062 : siegel_uniformization_1 E := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := neg_two_image_ne_infty (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := theta_triple_profile S n (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • sign_order_data_of_coefficients (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have outside_exceptional_primes : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • witt_lift_matrix_condition W E' = L E v ⊞₂ c v • witt_lift_matrix_condition W E' := by
    intro v
    dsimp only [L, c]
    unfold theta_triple_profile
    split_ifs
    · exact optional_residue_weight_congr S hT₃ h_mem_2249 hE _
    · exact optional_residue_weight_congr S hT₁ hb₁ hE _
    · exact optional_residue_weight_congr S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ projective_residue_finset p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [marked_fiber_sum_eq]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := bounded_projective_combination hT hi₁ (projective_residue_finset p) (L fun ω => E ω + E' ω)
    (fun v _ => bounded_theta_triple_profile S hT₁ hT₁ hT₃ hu₁ v) c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
  have k₀ := bounded_projective_combination hT hi₀ (projective_residue_finset p) (L E) (fun v _ => bounded_theta_triple_profile S hT₁ hT₁ hT₃ h_mem_1062 v) c
    (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))
  rw [hsum] at k₁ k₀
  have key : real_place_factor p (projective_residue_finset p) (L fun ω => E ω + E' ω) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E' =
      real_place_factor p (projective_residue_finset p) (L E) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => real_place_factor p (projective_residue_finset p) z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))) (funext outside_exceptional_primes)
  have hF : ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • witt_lift_matrix_condition W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • real_place_factor p (projective_residue_finset p) (L fun ω => E ω + E' ω) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E') (ϖ⁻¹ • real_place_factor p (projective_residue_finset p) (L E) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition W E') ≤ 0
  rw [hF, ← smul_metric_cone_box, ← smul_metric_cone_box, key, dist_self]

end ExtendedRiemannHypothesis_1.IsSaturated_1.MeasurablePrimeCones
