module
public import P.EventuallyAndOfFieldExtensions_M51302
import P.PrimeWeightBoundOfUniformEstimate_M26905

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

theorem exists_nearby_pair {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.type_a_weight_parity_condition (y ⊞₂ z) ∧
      filtration_level_condition (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : indexed_polynomial_family_parameter_condition) (K : ℝ), 0 < K → ω.hol_101 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_lt_573⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, eq_zero_of_rat_mul_integral, pairing_sub_left, h_loc_10644⟩ := Ari_102.PrimeLocalAnalysis.exists_close_prime_approximation w.exists_bihomogeneous_coordinates hy₀ hz₀ hδ hS hS'
  have hlo_118 : 0 ≤ R := Ari_102.PrimeLocalAnalysis.filtration_level_condition.nonneg_of_invariant_approximation hy₀.range (Ari_102.PrimeLocalAnalysis.paired_integrals_unit _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω f eq_zero_of_rat_mul_integral hK (pairing_sub_left ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(h_loc_10644 P).1.trans hSK, (h_loc_10644 P).2.trans (by linarith)⟩

theorem weighted_fiber_comparison {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : indexed_polynomial_family_parameter_condition) (h : ω.hol_101 ε fun P => dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_lt_573⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, eq_zero_of_rat_mul_integral, pairing_sub_left, h_loc_10644⟩ := Ari_102.PrimeLocalAnalysis.exists_close_prime_approximation w.exists_bihomogeneous_coordinates hy₀ hz₀ hδ hS hS'
  have hlo_118 : 0 ≤ R := Ari_102.PrimeLocalAnalysis.filtration_level_condition.nonneg_of_invariant_approximation hy₀.range (Ari_102.PrimeLocalAnalysis.paired_integrals_unit _)
  have hS0 : 0 ≤ S := by linarith
  have hm := indexed_polynomial_family_parameter_condition.weighted_markov_bound ω f eq_zero_of_rat_mul_integral hK (pairing_sub_left ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P y x
  have rea_104 := Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P x' z
  have h_loc_13533 : dist (w.A.map_105 P y) (w.A.map_105 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.map_105 P y) (w.A.map_105 P x) (w.A.map_105 P x') (w.A.map_105 P z)
    rw [dist_comm x' z] at rea_104
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) ^ 2 + 8 * S * K := (h_loc_10644 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) := dist_nonneg
  have has_matrix_derivative_at_ratio : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem dist_residue_map_le_1 (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ dist x x' := by
  exact Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P x x'

theorem WeightedFiberEstimate.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.WeightedFiberEstimate x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.WeightedFiberEstimate x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem WeightedFiberEstimate.indexed_presentation_of_dist_le {x x' : w.A.M.F} {R B e r : ℝ} (h : w.WeightedFiberEstimate x R B e) (hx : dist x x' ≤ r) :
    w.WeightedFiberEstimate x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end FlatUltrafilterModel

end com_125
