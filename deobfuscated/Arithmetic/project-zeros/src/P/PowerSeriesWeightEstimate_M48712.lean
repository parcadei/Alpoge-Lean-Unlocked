module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.RelativeDifferentialPointDataOfBounds_M23127
public import P.FiniteEncodingCriterion_M89999
public import P.ExistsUniformEncodingBounds_M49480
public import P.MapRingBifiltrationExpMulExp_M67056
public import P.MatrixBoundsOfEntrywiseApprox_M12085
public import P.LocalExponentSumSubCorrection_M86308

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_series_weight_estimate : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a s : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → galois_weight_type.power_series_evaluation_condition E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s →
      E.galois_weight_bound_1 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, szp_100⟩ := galois_weight_bound_of_power (L := L) k
  obtain ⟨k₂, c₂, product_index_transfer⟩ := finite_encoding_criterion (L := L) 0 k₁
  obtain ⟨k₃, c₃, h_loc_4271⟩ := ArithmeticOrbit.local_exponent_sum_sub_correction (L := L) k₂
  obtain ⟨c₄, h_loc_19040⟩ := ArithmeticOrbit.mab_100 (L := L) k₂
  obtain ⟨h_loc_8047, hframe⟩ := ArithmeticOrbit.valuation_comparison_of_linear_forms (L := L)
  obtain ⟨c₆, h_loc_15316⟩ := ArithmeticOrbit.exists_uniform_encoding_bounds (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max h_loc_8047 c₆)))), ?_⟩
  intro E hE m r a s hm h_loc_17113 hmn ha hs hr hle h_mem_1440
  have h₁ : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.AffineRelationSystem c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.AffineRelationSystem c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.AffineRelationSystem c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.AffineRelationSystem h_loc_8047 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.AffineRelationSystem c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine szp_100 E h₁ m r a hm h_loc_17113 hmn ha hr ?_
  intro h_le_8100
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, h_loc_15330, h_loc_19642, hD, h_loc_7224, h_arg_4918, h_arg_9575, h_arg_10361, h_arg_10311, h_loc_13344,
    h_arg_3314⟩ := hframe E h₅ m r a hm h_loc_17113 hmn ha hr h_le_8100
  have pairing_sub_left : E.EncodingSizeBounds m s E.top := (h_loc_15316 E h₆ m r s hm h_loc_17113 hmn hs hr h_le_8100).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact product_index_transfer E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D) hcard hm h_loc_17113 hmn ha hr (fun _ => pairing_sub_left) hU hA₁ hA₂ h_loc_15330 h_loc_19642
    (h_loc_19040 E h₄ m r a s hm h_loc_17113 hmn ha hs hr h_le_8100 D W h_loc_7224)
    (h_loc_4271 E h₃ m r a s hm h_loc_17113 hmn ha hs hr hle h_mem_1440 h_le_8100 D D₁ A₁ W hD h_arg_4918 hA₁ h_arg_10361 h_loc_13344)
    (h_loc_4271 E h₃ m r a s hm h_loc_17113 hmn ha hs hr hle h_mem_1440 h_le_8100 D D₂ A₂ W hD h_arg_9575 hA₂ h_arg_10311 h_arg_3314) h_le_8100

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
