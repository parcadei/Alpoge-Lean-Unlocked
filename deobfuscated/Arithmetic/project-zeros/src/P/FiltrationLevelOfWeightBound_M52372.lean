module

public import P.DistLeOfRareResidueError_M97387
public import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field
open scoped NNReal NumberField

theorem filtration_level_of_weight_bound {𝔏 : Type*} [CompleteValuedLattice 𝔏] (A : ℝ≥0) (x : Mri_100 𝔏) : filtration_level_condition (x.prime_weight_bound_of_uniform_estimate A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Mri_100.truncated_filtration_step, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [Mri_100.truncated_filtration_step, if_neg h1, if_neg (not_le.2 ha)]

namespace NumberFieldTopology_1

open MeasureTheory

theorem truncated_abs_sq_le_sub_sq {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem abs_le_ae_of_filtration_level {𝔏 : Type*} [CompleteValuedLattice 𝔏] {A : ℝ≥0} {z : Mri_100 𝔏} (hz : filtration_level_condition z A) :
    ∀ᵐ t ∂z.exists_computable_theta_level, |t| ≤ (A : ℝ) := by
  have hei_109 : z.exists_computable_theta_level (Set.Iio (-(A : ℝ))) = 0 := by
    have h := Mri_100.measure_below_eq_total_sub_step z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.exists_computable_theta_level.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [paired_integrals_eq_diagonal]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have h_loc_13721 : z.exists_computable_theta_level (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := Mri_100.measure_ici_eq_step z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), CompleteValuedLattice.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h_loc_13536 : z.exists_computable_theta_level (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null hei_109 h_loc_13721
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) h_loc_13536
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end NumberFieldTopology_1

open NumberFieldTopology_1 MeasureTheory in
theorem dist_approximation_le_1 {𝔏 : Type*} [CompleteValuedLattice 𝔏] (A : ℝ≥0) (x z : Mri_100 𝔏) (hz : filtration_level_condition z A) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂Mri_100.theta_add_two_smul x z, |p.2| ≤ (A : ℝ) := by
    have h := abs_le_ae_of_filtration_level hz
    rw [← Mri_100.coupling_snd_marginal x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (Mri_100.theta_add_two_smul x z) :=
    ((Mri_100.fst_mem_lp_two x z).sub (Mri_100.mem_lp_snd x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 ≤ dist x z ^ 2 := by
    rw [Mri_100.dist_truncate_sq A x, Mri_100.frame_dist_sq_eq_integral x z, ← Mri_100.map_fst_joint_measure x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => truncated_abs_sq_le_sub_sq hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact truncated_abs_sq_le_sub_sq hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem supported_on_variables_weight_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset prime_measure_index}
    {x : h.W.M.F} (hx : supported_on_variables I x) (A : ℝ≥0) : supported_on_variables I (x.prime_weight_bound_of_uniform_estimate A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at h1 ⊢
  unfold NormalizedMeasureAction.aeval_preserves_congruence at h1 ⊢
  rw [Fin_101.map_prime_weight, h1]

end ExtendedRiemannHypothesis_1.Sub_100
