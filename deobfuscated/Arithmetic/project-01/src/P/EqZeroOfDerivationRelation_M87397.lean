module

public import P.ExistsThresholdForLogBound_M45441
public import P.HasSumLogPrimeMulValuation_M39212
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102
open MetricCone Had_100

namespace Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem eq_zero_of_derivation_relation (n : v.T.toCommensurableSublatticeFamily.X) : v.b 0 n = 0 := by
  simpa using v.bound_smul 0 0 0 n

theorem dist_fixed_tripotent_le (y y' : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent y') ≤ dist y y' :=
  (v.filtration_projection_properties y y').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y')

theorem valuation_le_fixed_point_bound (y y' z z' : Mri_100 𝔏) :
    v.b y (v.exists_fixed_tripotent_of_idempotent z) - v.b y' (v.exists_fixed_tripotent_of_idempotent z') ≤ dist y y' * isi_100 z + isi_100 y' * dist z z' := by
  have compact_chart_density_gluing : ∀ w, v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent w) = 0 := fun w => (v.filtration_projection_properties w w).2.1
  have h₁ := (v.filtration_projection_properties y y').2.2.2.2 (v.exists_fixed_tripotent_of_idempotent z) ProjectiveKobayashiChain.o (compact_chart_density_gluing z) v.map_origin_eq_zero
  have h₂ := (v.filtration_projection_properties y' 0).2.2.2.2 (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent z') (compact_chart_density_gluing z) (compact_chart_density_gluing z')
  rw [v.base_value_eq_zero, v.base_value_eq_zero, v.dist_basepoint_eq_filtration_value] at h₁
  rw [v.eq_zero_of_derivation_relation, v.eq_zero_of_derivation_relation] at h₂
  have e₁ : dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation * isi_100 z.exists_maximal_ideal_of_valuation ≤ dist y y' * isi_100 z :=
    mul_le_mul (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y') (Mri_100.size_le_of_bounded_filtration v.pairing_singleton_eq_integral z) (matrix_norm_nonneg _) dist_nonneg
  have e₂ : dist y'.exists_maximal_ideal_of_valuation (0 : Mri_100 𝔏).exists_maximal_ideal_of_valuation * dist (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent z') ≤ isi_100 y' * dist z z' :=
    mul_le_mul (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y' 0) (v.dist_fixed_tripotent_le z z') dist_nonneg (matrix_norm_nonneg _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end Place_1

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem}

theorem prime_shift_pairing_zero_of_unit {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.prime_shift_pairing ℓ u y z = 0 := by
  rw [prime_shift_pairing, h, Nat.cast_zero, ((A.pl ℓ).filtration_projection_properties z z).2.2.2.1, Place_1.base_value_eq_zero, mul_zero]

theorem has_sum_prime_shift_pairing (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.prime_shift_pairing ℓ u y z) (A.local_exponent_sum_sub_correction u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.prime_shift_pairing ℓ 0 y z = 0 := fun ℓ => prime_shift_pairing_zero_of_unit (padicValInt.zero) y z
    simpa only [local_exponent_sum_sub_correction, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [weighted_bound_eq_prime_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    prime_shift_pairing_zero_of_unit (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem bilinear_dist_le (u : ℤ) (y y' z z' : A.M.F) :
    A.local_exponent_sum_sub_correction u y z - A.local_exponent_sum_sub_correction u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * isi_100 z + isi_100 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_prime_shift_pairing u y z).sub (has_sum_prime_shift_pairing u y' z'))
    ((has_sum_log_prime_mul_valuation u).mul_right _)
  have h := (A.pl ℓ).valuation_le_fixed_point_bound y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [gauss_valuation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast] at h
  rw [prime_shift_pairing, prime_shift_pairing, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem weighted_bound_zero (u : ℤ) (z : A.M.F) : A.local_exponent_sum_sub_correction u 0 z = 0 := by
  simp only [local_exponent_sum_sub_correction, prime_shift_pairing, Place_1.eq_zero_of_derivation_relation, mul_zero, finsum_zero]

theorem abs_weighted_pairing_le (u : ℤ) (y z : A.M.F) : |A.local_exponent_sum_sub_correction u y z| ≤ Real.log |(u : ℝ)| * (isi_100 y * isi_100 z) := by
  have h₁ := bilinear_dist_le u y 0 z z
  have h₂ := bilinear_dist_le u 0 y z z
  rw [weighted_bound_zero, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [isi_100]; linarith, by rw [isi_100]; linarith⟩

theorem scaled_valuation_distance_bound {v' u : ℤ} (wed_100 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.local_exponent_sum_sub_correction (v' * u ^ r) y z - A.local_exponent_sum_sub_correction u y w| ≤
      Real.log |(v' : ℝ)| * (isi_100 y * isi_100 z) + Real.log |(u : ℝ)| * (isi_100 y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.prime_shift_pairing ℓ (v' * u ^ r) y z - A.prime_shift_pairing ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (isi_100 y * isi_100 z) +
        Real.log ℓ * padicValInt ℓ u * (isi_100 y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul wed_100 (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [prime_shift_pairing, prime_shift_pairing, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have mab_100 : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * isi_100 z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [MetricCone.dist_smul_smul, ← mul_smul, measure_lower_bound, dist_comm _ w, isi_100]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).valuation_le_fixed_point_bound y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).valuation_le_fixed_point_bound y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left mab_100 (matrix_norm_nonneg y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (has_sum_prime_shift_pairing (v' * u ^ r) y z).sub (has_sum_prime_shift_pairing u y w)
  have bound := ((has_sum_log_prime_mul_valuation v').mul_right (isi_100 y * isi_100 z)).add
    ((has_sum_log_prime_mul_valuation u).mul_right (isi_100 y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end DenseRationalPlaceSystem

end Ari_102
