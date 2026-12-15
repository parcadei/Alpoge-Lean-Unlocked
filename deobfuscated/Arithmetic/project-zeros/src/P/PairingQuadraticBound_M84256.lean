module
public import P.AdjointInvariantProjector_M93831
import P.ExistsWeightedFiberApproximation_M11466

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeMeasureLimit

theorem pairing_quadratic_bound {A : DenseRationalPlaceSystem} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    isi_100 (y ⊞₂ ρ • x) * isi_100 x - ρ * isi_100 x ^ 2 ≤ matrix_family_bilinear_form y x + isi_100 y ^ 2 / (2 * ρ) := by
  have hN2 : isi_100 (y ⊞₂ ρ • x) ^ 2 = isi_100 y ^ 2 + (ρ : ℝ) ^ 2 * isi_100 x ^ 2 + 2 * ρ * matrix_family_bilinear_form y x := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]; ring
  have hq : isi_100 (y ⊞₂ ρ • x) * isi_100 x - ρ * isi_100 x ^ 2 - matrix_family_bilinear_form y x ≤ isi_100 y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (isi_100 (y ⊞₂ ρ • x) - ρ * isi_100 x)]
  linarith

end PrimeMeasureLimit

open PrimeMeasureLimit

theorem weighted_fiber_estimate_of_masked_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (w : FlatUltrafilterModel) (y x : w.A.M.F) (R D o Hx Rx PolarizedPeriodData T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.mul_volume_ball_le_lintegral_of_circle_average = 0 → w.WeightedFiberEstimate y R D o → satisfies_masked_bounds w.A x →
    isi_100 x ^ 2 ≤ Hx → w.WeightedFiberEstimate (ρ • x) Rx PolarizedPeriodData (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ PolarizedPeriodData →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.prime_pairing P y (t • x)) →
      w.WeightedFiberEstimate (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (matrix_family_bilinear_form y x + isi_100 y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + PolarizedPeriodData +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx PolarizedPeriodData T ρ t Qs γ hy0 hyA hx hxH h_mem_2162 hR hH h_loc_15028 h_loc_11024 hT h_le_1001 h_le_1058 hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have adj_101 : 0 < T := by linarith
  have h_le_5827 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_lt_505 : (0 : ℝ) < ρ := by linarith
  have exc_101 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [← hxe]; exact (w.A.toNormalizedMeasureAction.eventual_residue_invariants hx₀).1
  have hnx : isi_100 x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have h_le_6526 : w.d.D w₁ ≤ D := h₁.ht
  let ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A :=
    ⟨Qs, fun P => (w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x), fun P => ((w.A.pl P).filtration_projection_properties (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, wed_100, h_loc_17015, hν⟩ := exists_weighted_fiber_approximation_1 w h₁ hp0 h_mem_2162 hδ hδ1 hR h_loc_15028 rfl rfl
  have h_lt_346 := hν ν
  simp only [height_defect_eq_sub] at h_lt_346
  have h_loc_9650 : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [h_loc_9650] at h_lt_346
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have h_mem_2130 : ∀ z : w.A.M.F, z.mul_volume_ball_le_lintegral_of_circle_average = 0 → z.exists_maximal_ideal_of_valuation = z := fun z hz => by
    rw [Mri_100.exists_maximal_ideal_of_valuation, hz, neg_zero, Mri_100.scalar_action_zero]
  have h_loc_19430 : (t • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hx0, mul_zero]
  have h_loc_808 : (y ⊞₂ ρ • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have h_lt_325 : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have polynomial_criterion_of_level_bounds : local_divisor_measure ν = L * (t * isi_100 x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x)) ProjectiveKobayashiChain.o = L * (t * isi_100 x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).dist_basepoint_eq_filtration_value, h_mem_2130 _ h_loc_19430, gauss_valuation_smul]
  have hts' : local_divisor_measure ν ≤ L * t * Real.sqrt Hx := by
    rw [polynomial_criterion_of_level_bounds, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg h_lt_325 exc_101)
  have h_le_1117 : 0 ≤ local_divisor_measure ν := local_divisor_weight_nonneg ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ polynomial_sum_bound ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have weight_difference_bound : polynomial_sum_bound ν (y ⊞₂ ρ • x) - polynomial_sum_bound ν (ρ • x) ≤
      t * L * (matrix_family_bilinear_form y x + isi_100 y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have exh_100 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ exh_100
    have height_linear_forms_le := (le_abs_self _).trans ((w.A.pl P).abs_coordinate_le_mul_dist (y ⊞₂ ρ • x) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (t • x)))
    rw [(w.A.pl P).dist_basepoint_eq_filtration_value, h_mem_2130 _ h_loc_808, h_mem_2130 _ h_loc_19430, gauss_valuation_smul] at height_linear_forms_le
    have hlo := ((w.A.pl P).pairing_le_and_dist_sq_le (ρ • x) (t • x)).1
    rw [h_mem_2130 _ hp0, h_mem_2130 _ h_loc_19430, bilinear_form_smul_invariant, pairing_self_eq_norm_sq] at hlo
    have hk' := mul_le_mul_of_nonneg_left (pairing_quadratic_bound y x h_lt_505) exc_101
    have e1 : (t : ℝ) * (isi_100 (y ⊞₂ ρ • x) * isi_100 x - ρ * isi_100 x ^ 2) =
        isi_100 (y ⊞₂ ρ • x) * (t * isi_100 x) - ρ * t * isi_100 x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (polynomial_sum_lipschitz ν w₁ y)).1
  have h_le_601 : dist w₁ y * local_divisor_measure ν ≤ o * local_divisor_measure ν := mul_le_mul_of_nonneg_right hd₁ h_le_1117
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := dist_translate_scaled_sum w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have h_loc_23247 := (abs_le.mp (polynomial_sum_lipschitz ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * local_divisor_measure ν ≤ (o + 1 / T) * local_divisor_measure ν :=
    mul_le_mul_of_nonneg_right hdist h_le_1117
  have h_loc_22832 := mul_le_mul_of_nonneg_right hE h_le_1117
  have hlo_101 : (2 * o + 2 * (1 / T)) * local_divisor_measure ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * local_divisor_measure ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' h_le_1117 (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have spe_100 : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have finite_prime_condition_of_max_valuation_diff : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * local_divisor_measure ν =
      o * local_divisor_measure ν + (o + 1 / T) * local_divisor_measure ν + 1 / T * local_divisor_measure ν := by ring
  refine ⟨v, ⟨wed_100.fin, wed_100.mean, wed_100.range, ?_⟩, hdist⟩
  linarith only [h_lt_346, h_le_6526, hw₁, h_le_601, h_loc_23247, hvv', h_loc_22832, hby, weight_difference_bound, hlo_101, e2]

end ExtendedRiemannHypothesis_1
