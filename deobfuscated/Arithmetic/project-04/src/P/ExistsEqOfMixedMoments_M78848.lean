module

public import P.ExistsThresholdForLogBound_M45441
import P.ExistsComputableGrowthExponent_M88990
import P.ExistsUniformWeightPowerBound_M00188
import P.DistNormalizeLeOfZero_M88122
import P.InfStepLeSumStep_M77897
import P.HasSumLogPrimeMulValuation_M39212
import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open MetricCone DenseRationalPlaceSystem

theorem sum_int_ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def finite_place_sum_bound (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_bad_places_iff {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ finite_place_sum_bound u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem eventually_disjoint_of_place_ne {u v : ℕ} (hu : u ≠ 0) (wed_100 : v ≠ 0) (h : u.Coprime v) : Disjoint (finite_place_sum_bound u) (finite_place_sum_bound v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((mem_bad_places_iff hu).1 h₁) ((mem_bad_places_iff wed_100).1 h₂))

theorem sum_log_prime_mul_valuation_eq_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ finite_place_sum_bound u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := has_sum_log_prime_mul_valuation u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((mem_bad_places_iff hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : DenseRationalPlaceSystem}

theorem interval_endpoint_difference_bound {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.local_exponent_sum_sub_correction u y z = ∑ ℓ ∈ finite_place_sum_bound u, A.prime_shift_pairing ℓ u y z :=
  weighted_bound_eq_prime_sum (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (mem_bad_places_iff hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem exists_uniform_weight_power_bound (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) : isi_100 z ≤ R :=
  (scale_radius_one_iff.2 hz).exists_computable_growth_exponent.exists_uniform_weight_power_bound R.cast_nonneg A.mass.le

theorem size_le_of_bounded_filtration (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) : isi_100 z.exists_maximal_ideal_of_valuation ≤ R :=
  (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass z).trans (exists_uniform_weight_power_bound hz)

theorem abs_projection_le_of_bounded (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) : |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ R :=
  (Mri_100.abs_coordinate_le_norm (L := A.M.Sub Unit) A.mass z).trans (exists_uniform_weight_power_bound hz)

def prime_coordinate_weight_1 (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - Fin_101.eta_100 (z.step (R - j))

theorem coordinate_weight_mem_unit_interval (j : Fin (2 * R)) : prime_coordinate_weight_1 z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((Fin_101.ratio_multiplier_mono le_top).trans_eq A.mass), sub_le_self _ (Fin_101.subspace_measure_nonneg_1 _)⟩

theorem sum_steps_eq_dot_product (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) : ∑ j, prime_coordinate_weight_1 z R j = R - z.mul_volume_ball_le_lintegral_of_circle_average := by
  have h := hz.projection_coloring_eq
  rw [← Fin.sum_univ_eq_sum_range fun i => Fin_101.eta_100 (z.step (R - i)), A.mass] at h
  simp only [prime_coordinate_weight_1, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def exists_eq_of_mixed_moments (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), prime_coordinate_weight_1 z R j * j

theorem mixed_moment_quantity_nonneg : 0 ≤ exists_eq_of_mixed_moments z R := Finset.sum_nonneg fun j _ => mul_nonneg (coordinate_weight_mem_unit_interval j).1 (Nat.cast_nonneg _)

theorem mixed_moment_le_twice_radius_sq : exists_eq_of_mixed_moments z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (coordinate_weight_mem_unit_interval j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem weighted_sum_affine_identity (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, prime_coordinate_weight_1 z R j * f j = α * (R - z.mul_volume_ball_le_lintegral_of_circle_average) - β * exists_eq_of_mixed_moments z R := by
  rw [← sum_steps_eq_dot_product hz, exists_eq_of_mixed_moments, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem log_bound_of_le_sq {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : scaled_observable_preserves_invariant_tensors m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (integral_bound_mono_1 h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [scaled_observable_preserves_invariant_tensors]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end IntegralMatrices
end Ari_102
