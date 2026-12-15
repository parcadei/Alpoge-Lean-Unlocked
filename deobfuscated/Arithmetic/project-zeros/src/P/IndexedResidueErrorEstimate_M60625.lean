module

public import P.AdjointInvariantProjector_M93831
public import P.ResidueCellEstimate_M85243
public import P.SmulFinsetSumCharacter_M59674
public import P.CoordinateEventRelation_M57587
public import P.SquareCornerBounds_M08298
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.ExistsBoundedAnnihilatorOfAeval_M42762
import P.FiltrationEstimateOfIndep_M23301
import P.SumCharacterEqJointCondition_M70864
import P.CharacteristicFamilyPostcomp_M47067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' bounded_range_condition : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem indexed_residue_error_estimate {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (prime_bound_le : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (residue_family_transform ch X₁ E X' k) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.invariant_pair_value N J (residue_family_transform ch X₁ E X') ⊞₂ ρ • w.residue_coordinate_family ch X₁ E)
        ((prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨h_loc_10340, h_loc_23300⟩ := joint_iff_marginals_and_independence.mp hU
  have h_loc_13590 : ∀ k, siegel_uniformization_1 (X₁ k) := fun k => (PrimeIndexedMeasures.uniform_marginals_and_independence (h_loc_10340 k)).1
  have h_loc_6201 : ∀ k, siegel_uniformization_1 (X' k) := fun k => (PrimeIndexedMeasures.uniform_marginals_and_independence (PrimeIndexedMeasures.uniform_marginals_and_independence (h_loc_10340 k)).2.1).2.1
  have h_loc_14659 : ∀ k, siegel_uniformization_1 (exi_114 (X₁ k) (E k)) := fun k =>
    FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _
      (FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _).symm) _ (h_loc_10340 k))
  have h_loc_16544 : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω)) :=
    FiniteIndexData.uniformization_comp_1 (padic_coefficient_pi fun _ => FiniteIndexData.fst_satisfies_prime_condition) _
      (FiniteIndexData.uniformization_comp_1 (padic_coefficient_pi fun _ => FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _).symm) _ hU)
  have h_loc_7275 : ∀ k, siegel_uniformization_1 (residue_family_transform ch X₁ E X' k) :=
    (joint_iff_marginals_and_independence.mp (coordinate_event_relation (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, bou_100 (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (residue_family_transform ch X₁ E X' k)) ∧
      ((J k.1).Y (residue_family_transform ch X₁ E X' k)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨bou_100.mono ((J k.1).fix _ (h_loc_7275 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [residue_family_transform, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (h_loc_7275 k)⟩
  have hB : ∀ k, bou_100 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro k
    split_ifs with h
    · exact ⟨bou_100.mono ((ζ' k.1 h).fix _ (h_loc_6201 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (h_loc_6201 k)⟩
    · exact ⟨bou_100.mono ((J k.1).fix _ (h_loc_13590 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (h_loc_13590 k)⟩
  have hC : ∀ k, bou_100 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro k
    split_ifs with h
    · exact ⟨bou_100.mono ((Inv_100.differential_height_data_of_coordinates_2 (w := w) ρ).fix _ (h_loc_14659 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [exi_114, e.1, e.2.1],
        (Inv_100.differential_height_data_of_coordinates_2 (w := w) ρ).mean _ (h_loc_14659 k)⟩
    · exact ⟨FiniteIndexData.bounded_parameter_set_zero_2 _, FiniteIndexData.projection_zero⟩
  have hAC : ∀ k, bou_100 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (residue_family_transform ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (residue_family_transform ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun k => ⟨ModularMeasures.exists_uniform_witt_bound_1 (hA k).1 (hC k).1, by rw [Mri_100.filtration_sum_projection, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, bou_100 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun k => ⟨ModularMeasures.exists_uniform_witt_bound_1 (hB k).1 (hC k).1, by rw [Mri_100.filtration_sum_projection, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := character_eq_sum_over_coordinates (w := w) (ch := ch) X₁ E h_loc_16544 ρ
  have h_loc_9239 : w.invariant_pair_value N J (residue_family_transform ch X₁ E X') =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N => (J k.1).Y (residue_family_transform ch X₁ E X' k) := rfl
  have valuation_algebra_map := (filtration_estimate_of_indep h_loc_23300 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have degree_weight_3 := (filtration_estimate_of_indep h_loc_23300 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, h_loc_9239, valuation_algebra_map, degree_weight_3, dist_sum_sq_eq_sum w.A h_loc_23300 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (residue_family_transform ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : residue_family_transform ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [residue_family_transform, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact prime_bound_le
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.ResidueDistribution_6
