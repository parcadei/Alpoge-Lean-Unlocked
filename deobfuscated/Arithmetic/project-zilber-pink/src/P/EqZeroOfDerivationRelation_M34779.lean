module
public import P.PolynomialSumBound_M52273
public import P.WeightedFiberComparison_M05796
public import P.EqZeroOfDerivationRelation_M91936
public import P.ExistsThresholdForLogBound_M45441
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem height_defect_eq_sub (ν : h.LocalDivisorSpaces) (y : h.W.M.F) : h.local_divisor_weight ν y = h.height_1 y - polynomial_sum_bound ν y := rfl

theorem height_transform_eq (y : h.W.M.F) : h.height_1 y.exists_maximal_ideal_of_valuation = h.height_1 y := by
  have e := h.height_smul_translate 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [Mri_100.exists_maximal_ideal_of_valuation]
  exact e

private theorem unit_subspace_diagonal_eq_one : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]
  exact h.W.mass

private theorem log_place_weight_nonneg_1 (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p := by
  unfold Ext.log_place_weight
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem polynomial_sum_bound_invariant (ν : h.LocalDivisorSpaces) (y : h.W.M.F) : polynomial_sum_bound ν y.exists_maximal_ideal_of_valuation = polynomial_sum_bound ν y := by
  unfold polynomial_sum_bound
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.exists_alg_closed_valuation_extension p).bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [Mri_100.exists_maximal_ideal_of_valuation, e]

variable (h) in
theorem local_divisor_weight_transform_eq (ν : h.LocalDivisorSpaces) (y : h.W.M.F) : h.local_divisor_weight ν y.exists_maximal_ideal_of_valuation = h.local_divisor_weight ν y := by
  rw [height_defect_eq_sub, height_defect_eq_sub, height_transform_eq, polynomial_sum_bound_invariant]

theorem local_divisor_weight_nonneg (ν : h.LocalDivisorSpaces) : 0 ≤ h.local_divisor_measure ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_place_weight_nonneg_1 h p) dist_nonneg

theorem polynomial_sum_lipschitz (ν : h.LocalDivisorSpaces) (y y' : h.W.M.F) :
    |polynomial_sum_bound ν y - polynomial_sum_bound ν y'| ≤ dist y y' * h.local_divisor_measure ν := by
  unfold polynomial_sum_bound MaskedCoefficientBounds.local_divisor_measure
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.log_place_weight p := log_place_weight_nonneg_1 h p
  have key := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties y y').2.2.2.2 (ν.n p) ProjectiveKobayashiChain.o (ν.compact_chart_density_gluing p) (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero
  simp only [(h.exists_alg_closed_valuation_extension p).base_value_eq_zero, sub_zero] at key
  have hc : dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation ≤ dist y y' := Mri_100.dist_normalize_le_of_zero (unit_subspace_diagonal_eq_one h) y y'
  calc |h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p) - h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y' (ν.n p)|
      = h.log_place_weight p * |(h.exists_alg_closed_valuation_extension p).b y (ν.n p) - (h.exists_alg_closed_valuation_extension p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.log_place_weight p * (dist y y' * dist (ν.n p) ProjectiveKobayashiChain.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by ring

theorem dist_projection_eq_abs (y : h.W.M.F) : dist y.exists_maximal_ideal_of_valuation y = |y.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [dist_comm]
  exact number_field_zeta_condition.RealScaleEstimates.dist_normalized_eq_abs_shift (unit_subspace_diagonal_eq_one h) y

theorem projection_weighted_sum_eq_zero {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (prime_power_fiber_scaling_finset_sum s p).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem eq_zero_of_derivation_relation (p : PadicComplexValuation L) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) : (h.exists_alg_closed_valuation_extension p).b 0 n = 0 := by
  have e := (h.exists_alg_closed_valuation_extension p).bound_smul 0 0 (0 : h.W.M.F) n
  rw [MetricCone.smul_zero_1, Mri_100.scalar_action_zero, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem local_divisor_weight_zero (ν : h.LocalDivisorSpaces) : h.local_divisor_weight ν 0 = 0 := by
  rw [height_defect_eq_sub, h.number_field_height_zero_1]
  simp [polynomial_sum_bound, eq_zero_of_derivation_relation]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem exists_nearby_small_projection {x : w.W.M.F} {R B e δ : ℝ} (hx : w.WeightedFiberEstimate x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.type_a_weight_parity_condition q ∧ scale_radius_condition_1 q δ (R + 2) ∧ w.height_1 q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_loc_21451⟩ := hy.modular_transition hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_loc_21451⟩

theorem fold_add_parity_and_radius {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.type_a_weight_parity_condition q ∧ scale_radius_condition_1 q δ (R + 2)) →
      w.type_a_weight_parity_condition (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → scale_radius_condition_1 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.LocalDivisorSpaces, w.local_divisor_weight ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.local_divisor_weight ν)).sum + l.length * (w.extension_set_of_finset * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.exists_bounded_local_ideal_expansion.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [local_divisor_weight_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have root_relations : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
    have hK : 0 ≤ w.extension_set_of_finset * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, box_zero_eq_top, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_loc_21765 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.estimate_add_pairing_le hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := scale_radius_condition_1.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.radial_contraction.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (scale_radius_condition_1.mono' hx.2 root_relations)
          (scale_radius_condition_1.mono' hm h_loc_21765) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end com_125.Field.Quantitative_1
