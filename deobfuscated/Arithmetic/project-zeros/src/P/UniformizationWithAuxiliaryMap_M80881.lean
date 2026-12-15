module

public import P.UniformizationRowSum_M01645
import P.ExistsResidueSpecialization_M78143
import P.MatrixBoundsOfEntrywiseApprox_M59184
import P.EventFunctionalMono_M01722
import P.BoundedParameterSetOfLoc_M68071
import P.FinsetSumCharacterCongr_M90102
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem uniformization_with_auxiliary_map (S : DerivationEmbeddingInvariance D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) (ϱ : ℝ≥0) {G : characteristic_locus → σ → ZMod (p ^ n)}
    {T : characteristic_locus → Θ} (hG : siegel_uniformization_1 G) (h_loc_5913 : Indep G T) {y : W.M.F} (hy : bou_100 T y) :
    (y ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A G) ⊞₂ ϱ • witt_lift_matrix_condition W T = y ⊞₂ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A G ⊞₂ ϱ • witt_lift_matrix_condition W T) := by
  set c : characteristic_locus → Unit := fun _ => () with hc
  have h_loc_11770 : Loc T := h_loc_5913.2.1
  have h_loc_20813 : Loc (exi_114 G T) := Loc.exi_114 h_loc_5913.1 h_loc_11770
  have h_le_1276 : Indep c (exi_114 G T) := (ResidueSums.indep_const_of_loc h_loc_20813).symm
  have h_loc_6340 : Indep c T := (ResidueSums.indep_const_of_loc h_loc_11770).symm
  have h_loc_24379 : Indep G (exi_114 c T) := (Indep.indep_pair_reassoc h_le_1276 h_loc_5913).2
  have hm := (com_125.Cone.equivariant_of_nonnegative_bounds S hA).preserved_under_nonneg_shift G hG
  have hmf : bou_100 G (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A G) := com_125.Cone.bounded_parameter_of_uniform S hA hG
  have h0 : mem_polar_cone_1 (0 : W.M.F) := PrimeMeasureTheory_1.zero_mem_polar_cone
  have h_loc_12695 : bou_100 c (0 : W.M.F) := fun g _ => pri_109 g
  have hF : bou_100 T (ϱ • witt_lift_matrix_condition W T) := ModularMeasure_3.bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_11770) ϱ
  have e1 := WeightFiltrationSplitting.polar_cone_parameter_comparison h_loc_24379 h_loc_6340 hm hmf h0 h_loc_12695 hy hF
  have e2 := WeightFiltrationSplitting.polar_cone_parameter_comparison h_le_1276 h_loc_5913 h0 h_loc_12695 hm hmf hy hF
  simp only [box_zero_eq_top, zero_box_add_1] at e1 e2
  rw [binary_sum_comm y, ← e1, e2]

theorem theta_relation_uniform_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0} (h_loc_1054 : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ)
    {F : characteristic_locus → σ → ZMod (p ^ n)} {T : characteristic_locus → Θ} (hU : siegel_uniformization_1 (exi_114 F T)) {y : W.M.F} (hy : bou_100 T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • witt_lift_matrix_condition W T =
      (y ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F) ⊞₂ ϱ • witt_lift_matrix_condition W T := by
  classical
  obtain ⟨h_mem_1520, -, h_le_5388⟩ := uniform_pair_iff.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨h_loc_14964, h_arg_11532⟩ := h_le_5388.finite_polynomial_system_estimate h_mem_1520 e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at h_loc_14964 h_arg_11532
  have hshift : com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • witt_lift_matrix_condition W T =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F ⊞₂ ϱ • witt_lift_matrix_condition W T := by
    obtain ⟨hle_121, hi'⟩ := h_le_5388.finite_polynomial_system_estimate h_mem_1520 fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := independent_shift_identity (com_125.Cone.equivariant_of_nonnegative_bounds S hA).eqv (com_125.Cone.family_le_scaled_matrix S hA h_loc_1054) hle_121 hi'
      fun d α => φ α d
    have h_loc_18213 : ∀ α, siegel_uniformization_1 fun ω => F ω α := fun α =>
      h_mem_1520.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have h_loc_6740 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F :=
      finset_sum_character_congr_1 fun α _ => com_125.Cone.filtration_increments_scale_invariant S (hA α) (u α) (h_loc_18213 α)
    rw [h_loc_6740] at key
    exact key
  rw [uniformization_with_auxiliary_map S hA ϱ h_loc_14964 h_arg_11532 hy, uniformization_with_auxiliary_map S hA ϱ h_mem_1520 h_le_5388 hy, hshift]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
