module
public import P.UniformScaleEstimate_M87392
public import P.SumSumEqDiagonal_M60463
public import P.PairingResidueWeights_M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

private theorem sum_filtration_increments_congr (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a j μ = a' j μ) (E : characteristic_locus → ZMod (p ^ n)) :
    com_125.sum_filtration_increments S n a E = com_125.sum_filtration_increments S n a' E := by
  unfold com_125.sum_filtration_increments
  refine finset_sum_character_congr_1 fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
  · simp [com_125.mat_100, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

private theorem homogeneous_profile_congr (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a α j μ = a' α j μ) (E : characteristic_locus → σ → ZMod (p ^ n)) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a E = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a' E := by
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  exact finset_sum_character_congr_1 fun α _ => sum_filtration_increments_congr S n (h α) _

private theorem optional_weight_scale (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (n : ℕ) {r : ℕ} {a a' : SignOrderData r}
    (h : ∀ i j, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, a i j μ = a' i j μ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v : marked_geometric_fiber) :
    optional_residue_weight S n a Z v = optional_residue_weight S n a' Z v := by
  cases v with
  | none => exact homogeneous_profile_congr S n (fun i => h (Fin.rev i)) Z
  | some t => exact homogeneous_profile_congr S n h _

private theorem projective_scale_identity (ϖ : ℝ≥0) (v : Fin 3) : ϖ * bounded_weighted_family_estimate (faithful_killing_representation v) = 5 * ϖ * (exists_bounded_projective_scaling v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [bounded_weighted_family_estimate, faithful_killing_representation, exists_bounded_projective_scaling, A] <;> norm_num <;> ring

theorem measurable_tail_estimate (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (h_loc_19757 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥)
    (h_arg_4114 : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n))
    (hE : siegel_uniformization_1 fun o α => E α o) :
    dist ((w.core P).exi_102 (ϖ⁻¹ • real_place_factor (P : ℕ) (projective_residues_1 P) (fun x => (ϖ * bounded_weighted_family_estimate (faithful_killing_representation (projective_residue_class P x))) •
        prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
          optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            com_125.Cone.pri_103 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (faithful_killing_representation (projective_residue_class P x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem P (some 0))))
      ((w.core P).exi_102 (((5 * m : ℕ) : ℝ≥0) • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => com_125.Cone.pri_103 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have h_loc_18809 : Ari_102.Pri_101.ima_100 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.exists_int_of_linear_tests.1 P
  have h_ne_zero_1094 : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with h_arg_3359
  set J' : Set ℝ := 𝒥 ∩ Ari_102.Pri_101.ima_100 (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with h_arg_3774
  have hγ : ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [h_arg_3359, h_arg_3774, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [h_arg_3359, h_arg_3774, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have h_loc_11788 : ∀ j, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ),
      com_125.Cone.pri_103 sc.n γ j μ = com_125.Cone.pri_103 sc.n γ' j μ := by
    intro j μ hμ
    unfold com_125.Cone.pri_103
    split_ifs
    · exact hγ μ hμ
    · rfl
  have h_measurable_58 : MeasurableSet J' := h_arg_1708.inter (h_loc_18809 ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator h_measurable_58
  have noe_100 : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [h_arg_3774]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : com_125.nonnegative_function_family_bound sc.n (com_125.Cone.pri_103 sc.n γ') := com_125.Cone.projection_bound_of_measurable hmeas noe_100 le_rfl
  have hUT : sign_order_condition_1 sc.n (sign_order_data m sc.n γ') := fun i => by
    unfold sign_order_data
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : characteristic_locus → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with h_arg_7554
  have int_109 : siegel_uniformization_1 Z := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.curry _ _ _)
  have h_lt_1098 : ∀ k, siegel_uniformization_1 fun ω => Z ω k := siegel_uniformization_1.tendsto_of_flat_valuation_transfer (E := fun k ω => Z ω k) int_109
  have h_loc_8545 : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ Ari_102.Pri_101.ima_100 (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := h_arg_4114 hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := measurable_interval_bound (w.sys P h7) w.exists_int_of_linear_tests sc.one_le_parameter h7 h_loc_19757 int_109 h_measurable_58 h_loc_8545
  have hL : (fun x => (ϖ * bounded_weighted_family_estimate (faithful_killing_representation (projective_residue_class P x))) • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
      optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • com_125.Cone.pri_103 sc.n γ)
        (fun o i => E (k, i) o) (faithful_killing_representation (projective_residue_class P x))) =
      fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        optional_residue_weight (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (exists_bounded_projective_scaling (projective_residue_class P x)).toNNReal) • sign_order_data m sc.n γ')
          (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class P x)) := by
    funext x
    rw [projective_scale_identity, smul_finset_sum_character]
    refine finset_sum_character_congr_1 fun k _ => ?_
    rw [optional_residue_weight_smul (w.sys P h7) hUT _ (h_lt_1098 k)]
    congr 1
    refine optional_weight_scale (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [sign_order_data, Pi.smul_apply]
    rw [h_loc_11788 j μ hμ]
  have h_loc_19616 : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => com_125.Cone.pri_103 sc.n γ) (fun o i => E (k, i) o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => com_125.Cone.pri_103 sc.n γ') fun ω => Z ω k :=
    finset_sum_character_congr_1 fun k _ => homogeneous_profile_congr (w.sys P h7) sc.n (fun _ j μ hμ => h_loc_11788 j μ hμ) _
  have h_le_8075 : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • com_125.Cone.pri_103 sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => com_125.Cone.pri_103 sc.n γ') fun ω => Z ω k := by
    rw [smul_finset_sum_character]
    exact finset_sum_character_congr_1 fun k _ => com_125.Cone.weighted_span_nnreal_smul (w.sys P h7) (fun _ => hst) _ (h_lt_1098 k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, h_loc_19616, hc, ← smul_smul, ← h_le_8075, (w.core P).coordinate_map_isometry.dist_eq, MetricCone.dist_smul_smul,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration
