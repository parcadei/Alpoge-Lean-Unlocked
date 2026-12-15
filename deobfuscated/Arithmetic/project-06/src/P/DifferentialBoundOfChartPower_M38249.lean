module
public import P.ExistsIntegralTupleNonvanishing_M69650
public import P.FinitePlaceOrderMap_M61091
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

open Corollaries_1 AbcStatement_1 Real NumberField IsDedekindDomain Module
open scoped Classical

namespace PrimeValuations.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem finsum_multiplicity_mul_log_norm {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    (multiplicity w.asIdeal I : ℝ) * log (Ideal.absNorm w.asIdeal) = log (Ideal.absNorm I) := by
  have hf := finite_multiplicity_support hI
  have h2 := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw] at h2
  have h3 := congrArg (fun J => log (Ideal.absNorm J : ℕ)) h2
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at h3
  rw [log_prod fun w _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))] at h3
  simp only [log_pow] at h3
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw, h3]

theorem abs_norm_span_nat_cast (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 L)}) = n ^ finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem one_le_idempotent_weight : 1 ≤ weighted_idempotent_presentation w := by
  have n : w.valuation L (exists_nonzero_twisted_power_sum w : L) ≠ 0 := by simp [(twisted_power_sum_prime w).ne_zero]
  have h := twisted_power_sum_valuation_lt_one w
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [weighted_idempotent_presentation, finite_place_order]
  change 1 ≤ -WithZero.log (w.valuation L (exists_nonzero_twisted_power_sum w : L))
  omega

theorem place_weight_le_finrank : weighted_idempotent_presentation w ≤ finrank ℚ L := by
  rw [weighted_exponent_eq_span_multiplicity, Nat.cast_le, ← Nat.pow_dvd_pow_iff_le_right (twisted_power_sum_prime w).one_lt, ← abs_norm_span_nat_cast]
  refine (pow_dvd_pow_of_dvd ((nat_cast_mem_of_log_bound w _).1 (Ideal.absNorm_mem _)) _).trans ?_
  rw [← map_pow]
  exact map_dvd _ (pow_multiplicity_dvd _ _)

theorem weighted_sum_over_prime_eq_log {l : ℕ} (hl : l.Prime) :
    paired_frame_bound_of_det (fun w : HeightOneSpectrum (𝓞 L) => if finite_place_order w (l : L) = 0 then 0 else weighted_idempotent_presentation w) = log l := by
  have analytic_at_of_local_condition : (l : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have d : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h := finsum_multiplicity_mul_log_norm (Ideal.span_singleton_eq_bot.not.2 analytic_at_of_local_condition)
  rw [abs_norm_span_nat_cast, Nat.cast_pow, log_pow] at h
  rw [paired_frame_bound_of_det, div_eq_iff d, mul_comm (log l), ← h]
  refine finsum_congr fun w => ?_
  congr 1
  have e := finite_place_order_eq_multiplicity w analytic_at_of_local_condition
  rw [map_natCast] at e
  split_ifs with c
  · exact_mod_cast c.symm.trans e
  · have : exists_nonzero_twisted_power_sum w = l := by
      refine (Nat.prime_dvd_prime_iff_eq (twisted_power_sum_prime w) hl).1 ((nat_cast_mem_of_log_bound w l).1 ?_)
      by_contra n
      have := valuation_of_nonzero_constant_coeff w n
      rw [map_natCast] at this
      simp [finite_place_order, this] at c
    rw [weighted_exponent_eq_span_multiplicity, this]
    simp

variable {K : Type} [Field K] [NumberField K] [Algebra K L]

theorem weighted_place_sum_base_change {u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K)} (hu : ∀ w, prime_lies_over w (u w))
    {g : HeightOneSpectrum (𝓞 K) → ℝ} (hg : g.support.Finite) :
    paired_frame_bound_of_det (fun w => prime_ideal_index_1 (F := K) w * g (u w)) = paired_frame_bound_of_det g := by
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have iff (w v) : prime_lies_over w v ↔ u w = v :=
    ⟨fun h => HeightOneSpectrum.ext ((hu w).symm.trans h), fun h => h ▸ hu w⟩
  have h (v : HeightOneSpectrum (𝓞 K)) := finsum_primes_over (L := L) {v} (Set.finite_singleton v)
  simp only [Set.mem_singleton_iff, exists_eq_left, finsum_eq_if, iff] at h
  have e (w) : prime_ideal_index_1 (F := K) w * g (u w) * log (Ideal.absNorm w.asIdeal) = ∑ v ∈ hg.toFinset,
      g v * if u w = v then (prime_ideal_index_1 (F := K) w : ℝ) * log (Ideal.absNorm w.asIdeal) else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with c
    · ring
    · have : g (u w) = 0 := by simpa using c
      simp [this]
  rw [paired_frame_bound_of_det, paired_frame_bound_of_det, finsum_congr e, finsum_sum_comm, finsum_eq_sum_of_support_subset _ (s := hg.toFinset)
    (by simpa using Function.support_mul_subset_left _ _), Finset.sum_div, Finset.sum_div]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_finsum, mul_div_assoc, h, finsum_eq_single _ v fun x hx => if_neg hx, if_pos rfl, mul_div_assoc]
  · intro v _
    refine (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) ?_).subset fun w hw => ?_
    · exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.2 v.ne_bot
    · have : u w = v := by
        by_contra c
        simp [c] at hw
      exact (prime_dvd_map_iff_under_dvd w K _).2 (dvd_of_eq ((iff w v).2 this))

theorem local_invariant_algebra_map (p : ℕ) (j : K) : cont_diff_and_polynomial_of_linear_generators p (algebraMap K L j) = cont_diff_and_polynomial_of_linear_generators p j := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 K), prime_lies_over w v := fun w =>
    have := w.isPrime
    ⟨⟨w.asIdeal.comap (algebraMap _ _), inferInstance, mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩, rfl⟩
  choose u hu using hu
  rw [cont_diff_and_polynomial_of_linear_generators, cont_diff_and_polynomial_of_linear_generators, ← weighted_place_sum_base_change hu]
  · congr 1
    funext w
    have o := finite_place_order_map (hu w)
    have r : exists_nonzero_twisted_power_sum w = exists_nonzero_twisted_power_sum (u w) := by
      refine (Nat.prime_dvd_prime_iff_eq (twisted_power_sum_prime w) (twisted_power_sum_prime _)).1 ((nat_cast_mem_of_log_bound w _).1 ?_)
      have := (nat_cast_mem_of_log_bound (u w) _).2 dvd_rfl
      rwa [← hu w, Ideal.mem_comap, map_natCast] at this
    have e : weighted_idempotent_presentation w = prime_ideal_index_1 (F := K) w * weighted_idempotent_presentation (u w) := by
      rw [weighted_idempotent_presentation, weighted_idempotent_presentation, ← o, map_natCast]
      exact congrArg (fun n : ℕ => finite_place_order w (n : L)) r
    have e0 : (0 : ℤ) < prime_ideal_index_1 (F := K) w := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h => ?_
      have := one_le_idempotent_weight w
      rw [e, ← h] at this
      simp at this
    have a : (6 * p : L) = algebraMap K L (6 * p) := by simp [map_ofNat]
    rw [a, o, o, e, mul_ite, mul_zero]
    push_cast
    refine if_congr (and_congr ⟨fun h => ?_, fun h => ?_⟩ (mul_eq_zero_iff_left e0.ne')) rfl rfl <;> nlinarith
  · refine (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun v wed_100 => ?_
    have h : finite_place_order v j < 0 := by
      by_contra c
      simp [c] at wed_100
    have n : v.valuation K j ≠ 0 := fun n ↦ by simp [finite_place_order, n] at h
    change 1 < v.valuation K j
    rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simpa [finite_place_order] using h

theorem exists_eval_encoding (ι : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1) := by
  let V := (w.valuation L).valuationSubring
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp V.subtype)
  have a (x) : ι x ∈ O ↔ w.valuation L x ≤ 1 := by
    refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
    rcases V.mem_or_inv_mem x with m | m
    · exact m
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    obtain ⟨y, hy⟩ := (loc.map_nonunit ⟨_, m⟩ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
      simp [x0])))).exists_right_inv
    have : x⁻¹ * y = 1 := congrArg Subtype.val hy
    rw [(inv_mul_eq_one₀ x0).1 this]
    exact y.2
  have e : (O.valuation.comap ι).IsEquiv (w.valuation L) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (a x)
  exact ⟨O, fun x => ⟨a x, O.mem_nonunits_iff.trans e.lt_one_iff_lt_one⟩⟩

theorem differential_bound_of_chart_power : weierstrass_reduction_condition_6 := fun _ _ _ => ⟨fun w => ⟨one_le_idempotent_weight w, place_weight_le_finrank w⟩, fun _ => weighted_sum_over_prime_eq_log,
  fun _ _ _ f p j => letI := f.toAlgebra; local_invariant_algebra_map p j, fun ι w => exists_eval_encoding w ι⟩

end
end PrimeValuations.F
