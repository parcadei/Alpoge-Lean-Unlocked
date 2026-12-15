module
public import P.ExistsIterateCloseToConstant_M47972
public import P.DistResidueMapLe_M30227
public import P.ExistsThresholdForLogBound_M45441
import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

section Arith
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem height_defect_eq_sub (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (y : A.M.F) : d.local_divisor_weight ν y = d.D y - polynomial_sum_bound ν y := rfl

theorem height_transform_eq (y : A.M.F) : d.D y.exists_maximal_ideal_of_valuation = d.D y := by
  have h := d.density_shift_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [Mri_100.exists_maximal_ideal_of_valuation]
  exact h

theorem polynomial_sum_bound_invariant (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (y : A.M.F) : polynomial_sum_bound ν y.exists_maximal_ideal_of_valuation = polynomial_sum_bound ν y := by
  unfold polynomial_sum_bound
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [Mri_100.exists_maximal_ideal_of_valuation, h]

theorem local_divisor_weight_transform_eq (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (y : A.M.F) : d.local_divisor_weight ν y.exists_maximal_ideal_of_valuation = d.local_divisor_weight ν y := by
  rw [height_defect_eq_sub, height_defect_eq_sub, height_transform_eq, polynomial_sum_bound_invariant]

theorem local_divisor_weight_nonneg (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) : 0 ≤ local_divisor_measure ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem polynomial_sum_lipschitz (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (y y' : A.M.F) :
    |polynomial_sum_bound ν y - polynomial_sum_bound ν y'| ≤ dist y y' * local_divisor_measure ν := by
  unfold polynomial_sum_bound local_divisor_measure
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have exh_100 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).filtration_projection_properties y y').2.2.2.2 (ν.n ℓ) ProjectiveKobayashiChain.o (ν.compact_chart_density_gluing ℓ) (A.pl ℓ).map_origin_eq_zero
  simp only [(A.pl ℓ).base_value_eq_zero, sub_zero] at key
  have hc : dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation ≤ dist y y' := Mri_100.dist_normalize_le_of_zero (paired_integrals_unit A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg exh_100]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) ProjectiveKobayashiChain.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) exh_100
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) ProjectiveKobayashiChain.o) := by ring

theorem dist_projection_eq_abs (y : A.M.F) : dist y.exists_maximal_ideal_of_valuation y = |y.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [dist_comm]
  exact number_field_zeta_condition.RealScaleEstimates.dist_normalized_eq_abs_shift (paired_integrals_unit A) y

theorem projection_coloring_eq_zero_3 (y : A.M.F) : y.exists_maximal_ideal_of_valuation.mul_volume_ball_le_lintegral_of_circle_average = 0 := Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) y

theorem projection_weighted_sum_eq_zero {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (prime_power_fiber_scaling_finset_sum s p).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem eq_zero_of_derivation_relation (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).bound_smul 0 0 (0 : A.M.F) n
  rw [MetricCone.smul_zero_1, Mri_100.scalar_action_zero, NNReal.coe_zero, zero_mul] at h
  exact h

theorem local_divisor_weight_zero (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) : d.local_divisor_weight ν 0 = 0 := by
  rw [height_defect_eq_sub, d.degree_zero_1]
  simp [polynomial_sum_bound, eq_zero_of_derivation_relation]

end Arith

theorem scale_radius_condition_1.mono' {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R R' : ℝ} (h : scale_radius_condition_1 y δ R) (hR : R ≤ R') :
    scale_radius_condition_1 y δ R' := by
  have h' : filtration_level_condition y R' := filtration_level_condition.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : FlatUltrafilterModel)

theorem exists_nearby_small_projection {x : w.A.M.F} {R B e δ : ℝ} (hx : w.WeightedFiberEstimate x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.type_a_weight_parity_condition q ∧ scale_radius_condition_1 q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_loc_21451⟩ := hy.modular_transition w.exists_bihomogeneous_coordinates hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_loc_21451⟩

theorem fold_add_parity_and_radius {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.type_a_weight_parity_condition q ∧ scale_radius_condition_1 q δ (R + 2)) →
      w.A.type_a_weight_parity_condition (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → scale_radius_condition_1 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A, w.d.local_divisor_weight ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.local_divisor_weight ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, fun h => absurd rfl h, fun ν => ?_⟩
    simp [local_divisor_weight_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have root_relations : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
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
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := scale_radius_condition_1.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.local_divisor_weight_add_le ν w.exists_bihomogeneous_coordinates.box hδ (by linarith) hx.1 hl.1 (scale_radius_condition_1.mono' hx.2 root_relations) (scale_radius_condition_1.mono' hm h_loc_21765)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end com_125
