module
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.ProjectiveWeightEstimate_M06269
public import P.HomogeneousEliminationData_M89851

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime]

theorem projective_weight_prime_power_smul (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    projective_set_weight N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * projective_set_weight N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (weighted_point_scale_invariant N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show projective_set_weight N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * projective_set_weight N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem projective_set_weight_mul_zpow (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    projective_set_weight N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * projective_set_weight N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using projective_weight_prime_power_smul N n ω
  · have h := projective_weight_prime_power_smul N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem projective_residue_weight_bounds (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (projective_set_weight (projective_residues p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (projective_set_weight (projective_residues p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with h_loc_10146
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [h_loc_10146, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have h_loc_5161 : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [h_loc_10146, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (projective_set_weight (projective_residues p) ω : ℝ) = (p : ℝ) ^ i * projective_set_weight (projective_residues p) ω' := by
    conv_lhs => rw [hω]
    rw [projective_set_weight_mul_zpow, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [h_loc_5161]; field_simp
  have h_loc_21736 : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (ContinuousMeasureTheory_1.weight_sequence_bounds hp h_loc_21736 h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem projective_interval_weight_le (hp : 7 ≤ p) {η l μ : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : specialize_at_vanishing_parameter η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ exists_group_factorization η l) {ω : ℝ≥0}
    (h_loc_11953 : μ * ω ≤ l) : μ * ((3 * ω + projective_set_weight (projective_residues p) ω) / 2) ≤ l * (2 - η / 2) := by
  have h_loc_22453 : lo η l = l * (1 - η / 4) := rfl
  have h_loc_4268 : specialize_at_vanishing_parameter η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := projective_residue_weight_bounds hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + projective_set_weight (projective_residues p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + projective_set_weight (projective_residues p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < specialize_at_vanishing_parameter η l := by rw [h_loc_4268]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [h_loc_22453]; linarith
    rcases lt_trichotomy i 0 with mul_vec_mem_kernel | rfl | mul_vec_mem_kernel
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have abv_100 : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := projective_set_weight_upper_bound (projective_residues p) ω (card_residue_set_eq_three hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have h_le_825 : 5 * (projective_set_weight (projective_residues p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left h_le_825 hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem projective_set_weight_le (hp : 7 ≤ p) {η l μ : ℝ} (hlt_103 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ exists_group_factorization η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + projective_set_weight (projective_residues p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, exists_scaled_comparison_maps (projective_residues p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have h_loc_22453 : lo η l = l * (1 - η / 4) := rfl
  have h_loc_4268 : specialize_at_vanishing_parameter η l = l * (1 + η / 2) := rfl
  rw [h_loc_22453] at h1
  rw [h_loc_4268] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have tez_100 : 2 < 3 * (ω : ℝ) := by nlinarith
  have twm_100 : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (ContinuousMeasureTheory_1.weight_sequence_bounds hp tez_100 twm_100 OnePoint.infty).1
  refine ⟨?_, fun s => (ContinuousMeasureTheory_1.weight_sequence_bounds hp tez_100 twm_100 s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end com_125
