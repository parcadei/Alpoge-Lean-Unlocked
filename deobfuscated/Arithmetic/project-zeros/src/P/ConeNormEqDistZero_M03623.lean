module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ArithmeticIndicesPowerSeriesCondition_M80163
public import P.ExistsSmallRangeSequenceConstant_M12704
public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem cone_norm_eq_dist_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x : X) :
    isi_100 x = dist x 0 := by
  have h := dist_add_right_1 (0 : X) x
  rw [zero_box_add_1] at h
  rw [← h, dist_comm]

private theorem cone_norm_add_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : X) 0
  rw [box_zero_eq_top] at h
  simpa only [cone_norm_eq_dist_zero] using h

private theorem cone_sum_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} (s : Finset ι) :
    prime_power_fiber_scaling_finset_sum s (fun _ => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero_eq_top]

private theorem cone_norm_sum_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u : ι → X) : isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  have h := dist_finset_sum_le_sum_dist_1 s u (fun _ => (0 : X))
  rw [cone_sum_zero] at h
  simpa only [cone_norm_eq_dist_zero] using h

theorem weight_sequence_norm_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q, siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω)) →
      isi_100 (evaluate_weight_sequence F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := ArithmeticMeasures_1.exists_small_range_sequence_constant (L := L)
  obtain ⟨c₂, hc₂⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.joint_coordinate_measure (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_le_5730 : siegel_uniformization_1 X₀ := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω) hU
  have hXs : siegel_uniformization_1 (fun ω k => F.sequence_index_bound k ω) := FiniteMeasureModels.uniformization_right (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω) hU
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (F.sequence_index_bound k) := ((joint_iff_marginals_and_independence (E := F.sequence_index_bound)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using map_zeta_ratio) (by simpa using zero_le_one.trans map_zeta_ratio)
      (fun _ => ⟨F.one_le_m, F.m_le_n, F.m_le_z, ArithmeticMeasures_1.arithmetic_indices_power_series_condition F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.ultrafilter_bounded (E.ℛ.pow_100 F.y q X) := by
      simpa [prime_power_fiber_scaling_finset_sum] using h
    exact h'.1.2
  have hy₀ : isi_100 (E.ℛ.pow_100 F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm h_le_5730
  have uniform_points_of_torsion_orbit_sum : isi_100 F.distinguished_filtration ≤ F.M * E.sc.T := by
    show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)) ≤ F.M * E.sc.T
    refine (cone_norm_sum_le _ _).trans ?_
    calc ∑ k : Fin F.M, isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.sequence_index_bound k) hq₁ (h_loc_3096 k)
      _ = F.M * E.sc.T := by simp
  have adj_101 : 0 ≤ E.sc.T :=
    (show 0 ≤ isi_100 (E.ℛ.pow_100 F.y F.q X₀) by rw [cone_norm_eq_dist_zero]; exact dist_nonneg).trans hy₀
  calc isi_100 (evaluate_weight_sequence F X₀) ≤ isi_100 (E.ℛ.pow_100 F.y F.q X₀) + isi_100 F.distinguished_filtration := cone_norm_add_le _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ uniform_points_of_torsion_orbit_sum
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) adj_101

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1

end
