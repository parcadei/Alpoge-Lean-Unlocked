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
  have h := v.bound_smul 0 0 0 n
  rwa [Mri_100.scalar_action_zero, MetricCone.nnreal_zero_smul, NNReal.coe_zero, zero_mul] at h

theorem dist_fixed_tripotent_le (y y' : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent y') ≤ dist y y' :=
  (v.filtration_projection_properties y y').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y')

private theorem abs_sub_le_constant_mul_dist (y z z' : Mri_100 𝔏) :
    |v.b y (v.exists_fixed_tripotent_of_idempotent z) - v.b y (v.exists_fixed_tripotent_of_idempotent z')| ≤ isi_100 y * dist z z' := by
  have h := (v.filtration_projection_properties y 0).2.2.2.2 (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent z') (v.filtration_projection_properties z z).2.1
    (v.filtration_projection_properties z' z').2.1
  rw [v.eq_zero_of_derivation_relation, v.eq_zero_of_derivation_relation, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y 0) (v.dist_fixed_tripotent_le z z') dist_nonneg
    dist_nonneg)

theorem valuation_le_fixed_point_bound (y y' z z' : Mri_100 𝔏) :
    v.b y (v.exists_fixed_tripotent_of_idempotent z) - v.b y' (v.exists_fixed_tripotent_of_idempotent z') ≤ dist y y' * isi_100 z + isi_100 y' * dist z z' := by
  have h₁ := (v.filtration_projection_properties y y').2.2.2.2 (v.exists_fixed_tripotent_of_idempotent z) ProjectiveKobayashiChain.o (v.filtration_projection_properties z z).2.1 v.map_origin_eq_zero
  rw [v.base_value_eq_zero, v.base_value_eq_zero, sub_zero, sub_zero, v.dist_basepoint_eq_filtration_value] at h₁
  have h₂ := (le_abs_self _).trans (v.abs_sub_le_constant_mul_dist y' z z')
  have h₃ : dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation * isi_100 z.exists_maximal_ideal_of_valuation ≤ dist y y' * isi_100 z :=
    mul_le_mul (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y') (Mri_100.size_le_of_bounded_filtration v.pairing_singleton_eq_integral z) (MetricCone.matrix_norm_nonneg _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end Place_1

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem}

theorem prime_shift_pairing_zero_of_unit {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.prime_shift_pairing ℓ u y z = 0 := by
  rw [prime_shift_pairing, h, Nat.cast_zero, ((A.pl ℓ).filtration_projection_properties z z).2.2.2.1, (A.pl ℓ).base_value_eq_zero, mul_zero]

private theorem finite_support_prime_shift_pairing (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.prime_shift_pairing ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have wed_100 : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (prime_shift_pairing_zero_of_unit h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => wed_100 (by rw [h, padicValNat_zero_right])⟩

theorem has_sum_prime_shift_pairing (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.prime_shift_pairing ℓ u y z) (A.local_exponent_sum_sub_correction u y z) := by
  rw [local_exponent_sum_sub_correction, finsum_eq_sum _ (finite_support_prime_shift_pairing u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem abs_le_of_has_sum_majorant {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem bilinear_dist_le (u : ℤ) (y y' z z' : A.M.F) :
    A.local_exponent_sum_sub_correction u y z - A.local_exponent_sum_sub_correction u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * isi_100 z + isi_100 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_prime_shift_pairing u y z).sub (has_sum_prime_shift_pairing u y' z'))
    ((has_sum_log_prime_mul_valuation u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).valuation_le_fixed_point_bound y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [MetricCone.gauss_valuation_smul, MetricCone.dist_smul_smul] at h
  simp only [prime_shift_pairing, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem weighted_bound_zero (u : ℤ) (z : A.M.F) : A.local_exponent_sum_sub_correction u 0 z = 0 := by
  simp only [local_exponent_sum_sub_correction, prime_shift_pairing, Place_1.eq_zero_of_derivation_relation, mul_zero, finsum_zero]

theorem abs_weighted_pairing_le (u : ℤ) (y z : A.M.F) :
    |A.local_exponent_sum_sub_correction u y z| ≤ Real.log |(u : ℝ)| * (isi_100 y * isi_100 z) := by
  have h₁ := bilinear_dist_le u y 0 z z
  have h₂ := bilinear_dist_le u 0 y z z
  rw [weighted_bound_zero, sub_zero] at h₁
  rw [weighted_bound_zero, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, MetricCone.prime_local_map_zero] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (isi_100 y * isi_100 z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem scaled_valuation_distance_bound {v' u : ℤ} (wed_100 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.local_exponent_sum_sub_correction (v' * u ^ r) y z - A.local_exponent_sum_sub_correction u y w| ≤
      Real.log |(v' : ℝ)| * (isi_100 y * isi_100 z) +
        Real.log |(u : ℝ)| * (isi_100 y * dist w ((r : ℝ≥0) • z)) := by
  refine abs_le_of_has_sum_majorant ((has_sum_prime_shift_pairing _ y z).sub (has_sum_prime_shift_pairing u y w))
    (((has_sum_log_prime_mul_valuation v').mul_right _).add ((has_sum_log_prime_mul_valuation u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul wed_100 (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * isi_100 z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [MetricCone.measure_lower_bound, e, MetricCone.dist_smul_smul, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [prime_shift_pairing, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (isi_100 y * (a * isi_100 z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).abs_sub_le_constant_mul_dist y _ _).trans
          (mul_le_mul_of_nonneg_left hd (MetricCone.matrix_norm_nonneg _))) hl
    _ = _ := by ring

end DenseRationalPlaceSystem

end Ari_102
