module

public import P.ExistsThresholdForLogBound_M45441
import P.ExistsComputableGrowthExponent_M88990
import P.ExistsUniformWeightPowerBound_M00188
import P.DistNormalizeLeOfZero_M88122
import P.InfStepLeSumStep_M77897
import P.HasSumLogPrimeMulValuation_M39212
import P.Core_M38654

@[expose] public section

noncomputable section
namespace Ari_102
namespace IntegralMatrices
open MetricCone DenseRationalPlaceSystem

theorem sum_int_ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def finite_place_sum_bound (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_bad_places_iff {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ finite_place_sum_bound u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem eventually_disjoint_of_place_ne {u v : ℕ} (hu : u ≠ 0) (wed_100 : v ≠ 0) (h : u.Coprime v) :
    Disjoint (finite_place_sum_bound u) (finite_place_sum_bound v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((mem_bad_places_iff hu).1 hu') ((mem_bad_places_iff wed_100).1 hv'))

theorem sum_log_prime_mul_valuation_eq_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ finite_place_sum_bound u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (has_sum_log_prime_mul_valuation u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((mem_bad_places_iff hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : DenseRationalPlaceSystem}

theorem interval_endpoint_difference_bound {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.local_exponent_sum_sub_correction u y z = ∑ ℓ ∈ finite_place_sum_bound u, A.prime_shift_pairing ℓ u y z :=
  weighted_bound_eq_prime_sum (by exact_mod_cast hu) y z _ fun _ h =>
    (mem_bad_places_iff hu).2 (Int.natCast_dvd_natCast.1 h)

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
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have W := (scale_radius_one_iff.2 hz).exists_computable_growth_exponent
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [Mri_100.projection_coloring_eq_integral, integral_step_eq_sum one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [prime_coordinate_weight_1, ← sum_int_ioc_eq_sum_range_reverse R fun a => Fin_101.eta_100 (z.step a), hc, hm, Fin_101.val_eq_ratio_multiplier,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), paired_integrals_eq_diagonal]
  · simp [W.high a (by simpa using ha), CompleteValuedLattice.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def exists_eq_of_mixed_moments (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), prime_coordinate_weight_1 z R j * j

theorem mixed_moment_quantity_nonneg : 0 ≤ exists_eq_of_mixed_moments z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (coordinate_weight_mem_unit_interval j).1 (Nat.cast_nonneg _)

theorem mixed_moment_le_twice_radius_sq : exists_eq_of_mixed_moments z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (coordinate_weight_mem_unit_interval j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem weighted_sum_affine_identity (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, prime_coordinate_weight_1 z R j * f j = α * (R - z.mul_volume_ball_le_lintegral_of_circle_average) - β * exists_eq_of_mixed_moments z R := by
  rw [← sum_steps_eq_dot_product hz, exists_eq_of_mixed_moments, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem log_bound_of_le_sq {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    scaled_observable_preserves_invariant_tensors m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [scaled_observable_preserves_invariant_tensors]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold scaled_observable_preserves_invariant_tensors; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end IntegralMatrices
end Ari_102
