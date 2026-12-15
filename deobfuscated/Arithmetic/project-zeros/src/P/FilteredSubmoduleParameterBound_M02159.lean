module
public import P.NormFinsetSumLe_M64123
public import P.LeOfSqLeSqNonneg_M00442
public import P.FilteredSubmoduleDegreeBound_M47142

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtered_submodule_parameter_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r F → ∀ h_loc_20758 : ℕ, cF ≤ h_loc_20758 → ∀ (K : WittGaloisParameters E m r F h_loc_20758) (j : Fin 2)
      (A : characteristic_locus → mem_of_coordinate_extension E.w.D E.top), siegel_uniformization_1 A →
      thi_100 (fun ω => E.w.conjugate_integer_family 1 A ω ≠
        E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) ω) ≤ E.sc.τ / 4 →
      galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) - (E.Z ^ k)⁻¹ ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := PositiveDefiniteLatticeData.filtered_submodule_growth_bound hH k
  obtain ⟨c₂, f₂, h₂⟩ := PositiveDefiniteLatticeData.filtered_submodule_uniform_estimate hH k
  obtain ⟨c₃, f₃, h₃⟩ := PositiveDefiniteLatticeData.filtered_submodule_degree_bound hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

end
