module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyAndOfFieldExtensions_M51302
import P.PrimeWeightBoundOfUniformEstimate_M26905
import P.ExistsMaximalIdealOfValuation_M27479

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem card_basis_pos : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem residue_error_eq {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) : w.dist_le_of_rare_residue_error P y = w.map_105 (w.pair_of_node_eq_some P hP) y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  rw [dif_pos hP]
  rfl

private theorem residue_error_exception_bound {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) (f : PadicComplexValuation L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, f q * w.log_place_weight q ≤ B) :
    ω.hol_101 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.GermExpressionBound, f (w.pair_of_node_eq_some P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then f (w.pair_of_node_eq_some P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_basis_pos w
  have hT := hB (ω.S.attach.image fun P => w.pair_of_node_eq_some P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : PadicComplexValuation L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.pair_of_node_eq_some P.1 (hω P.2)) * w.log_place_weight (w.pair_of_node_eq_some P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), com_125.Field.Ext.log_place_weight, FlatUltrafilterModel.pair_of_node_eq_some]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem exists_nearby_pair {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.type_a_weight_parity_condition (y ⊞₂ z) ∧
      filtration_level_condition (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.height_1 (y ⊞₂ z) ≤ B + B' + w.extension_set_of_finset * S * (2 * S / δ) ∧
      ∀ (ω : indexed_polynomial_family_parameter_condition), w.GeneratedFunctionAlgebra ω → ∀ (K : ℝ), 0 < K →
        ω.hol_101 ((Fintype.card w.D : ℝ) * (B + B' + w.extension_set_of_finset * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.dist_le_of_rare_residue_error P (y ⊞₂ z)) (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_lt_573⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, eq_zero_of_rat_mul_integral, pairing_sub_left, h_loc_10644⟩ :=
    com_125.Field.MaskedCoefficientBounds.exists_close_prime_approximation w.toMaskedCoefficientBounds w.radial_contraction.box hy₀ hz₀ hδ hS hS'
  have hlo_118 : 0 ≤ R := Ari_102.PrimeLocalAnalysis.filtration_level_condition.nonneg_of_invariant_approximation hy₀.range (com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.extension_set_of_finset * S := mul_nonneg (by linarith [w.radial_contraction.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have exh_100 : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.extension_set_of_finset * S * Real.log (2 * S / δ) ≤ B + B' + w.extension_set_of_finset * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left exh_100 hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (residue_error_exception_bound w hω f eq_zero_of_rat_mul_integral hK fun T => (pairing_sub_left T).trans hH) le_rfl ?_
  intro P h_loc_14536 hP
  have hSp : P ∈ w.GermExpressionBound := hω h_loc_14536
  have hSK : 8 * S * f (w.pair_of_node_eq_some P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, rea_104⟩ := h_loc_10644 (w.pair_of_node_eq_some P hSp)
  simp only [residue_error_eq w hSp]
  exact ⟨hr1.trans hSK, rea_104.trans (add_le_add le_rfl hSK)⟩

theorem residue_measure_estimate (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ dist x x' := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  split_ifs with hP
  · exact com_125.Field.MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds _ x x'
  · simp

theorem weighted_fiber_comparison {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) (h : ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.extension_set_of_finset * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have hlo_118 : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact Ari_102.PrimeLocalAnalysis.filtration_level_condition.nonneg_of_invariant_approximation hy₀.range (com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, szp_100⟩ := w.exists_nearby_pair hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h (szp_100 ω hω K hK)) hε
  have hr1 := w.residue_measure_estimate P y x
  have rea_104 := w.residue_measure_estimate P x' z
  have h_loc_13533 : dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') (w.dist_le_of_rare_residue_error P z)
    rw [dist_comm x' z] at rea_104
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) := dist_nonneg
  have has_matrix_derivative_at_ratio : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem WeightedFiberEstimate.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.WeightedFiberEstimate x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.WeightedFiberEstimate x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem WeightedFiberEstimate.indexed_presentation_of_dist_le {x x' : w.W.M.F} {R B e r : ℝ} (h : w.WeightedFiberEstimate x R B e) (hx : dist x x' ≤ r) :
    w.WeightedFiberEstimate x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
