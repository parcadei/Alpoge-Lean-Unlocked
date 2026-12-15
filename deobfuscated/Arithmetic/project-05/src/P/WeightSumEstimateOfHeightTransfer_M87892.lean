import P.PrimeResidueOfResidueMeasure_M44110
import P.MatrixFamilyPairingComm_M10674

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.weight_sum_estimate
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem weight_sum_estimate_of_height_transfer (hT : HeightTransfer_1) : weight_sum_estimate := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at h_loc_24806
    obtain ⟨⟨hP1, hP2⟩, h_loc_4302⟩ := h_loc_24806
    have t := (hc P hP h_loc_4302).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have uniform_arithmetic_bounds := Ari_102.MetricCone.dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') (w P E) (w' P E)
    have exi_200 := dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (w P E ⊞₂ w' P E)
    linarith

theorem finite_bound_of_height_transfer (hT : HeightTransfer_1) : modular_relation_condition_3 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, h_loc_24806⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra eva_108
    push_neg at eva_108
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => eva_108 P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at h_loc_24806
  obtain ⟨⟨⟨hP1, hP2⟩, h_loc_4302⟩, h_le_3288⟩ := h_loc_24806
  obtain ⟨E, hE⟩ := hf P hP h_loc_4302
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP h_le_3288).2.2.1
  have exists_eval_growth_lipschitz : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (Ari_102.DenseRationalPlaceSystem.dist_map_to_residue_field_le (A := A) P).dist_le_mul y y'
  have separable_extension_valuation_aux : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have pairing_submodule_inclusion := dist_triangle4 (w P E) (A.map_105 P y) (A.map_105 P y') (w' P E)
  have conjugate_lower_left_eq_zero := dist_triangle4 (A.map_105 P y) (w P E) (w' P E) (A.map_105 P y')
  rw [dist_comm (w P E) (A.map_105 P y)] at pairing_submodule_inclusion
  rw [dist_comm (w' P E) (A.map_105 P y')] at conjugate_lower_left_eq_zero
  rw [abs_le]
  constructor <;> linarith

theorem nonnegative_sum_bound : coprimality_condition := fun _ _ hT => weight_sum_estimate_of_height_transfer hT

theorem nonnegative_family_estimate : residue_lifting_condition_1 := fun _ _ hT => finite_bound_of_height_transfer hT

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.weight_sum_estimate
