module
public import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain AbcStatement_1 Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem group_scheme_of_fiber_conditions (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  have is_unit_of_matrix_base_change : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  refine (Ideal.finite_factors is_unit_of_matrix_base_change).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hw]

omit [NumberField F] in
private theorem finite_primes_above_1 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  refine (S.finite_toSet.biUnion fun v _ => group_scheme_of_fiber_conditions (L := L) v).subset fun w hw => ?_
  obtain ⟨v, wed_100, h⟩ := hw
  exact Set.mem_biUnion wed_100 h

private noncomputable def combine_projector_height_bounds (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot

private theorem valuation_algebra_map_1 (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    w.valuation L (algebraMap F L x) =
      (combine_projector_height_bounds (F := F) w).valuation F x ^ (combine_projector_height_bounds (F := F) w).asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver (combine_projector_height_bounds (F := F) w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (combine_projector_height_bounds w) w x).symm

private theorem sum_log_norm_le (T : Finset (HeightOneSpectrum (𝓞 L)))
    (v : HeightOneSpectrum (𝓞 F))
    (hT : ∀ w ∈ T, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [← Finset.prod_image (f := fun I => I) fun a _ b _ h => HeightOneSpectrum.ext h]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.prime
    · simp only [Finset.mem_image]
      rintro _ ⟨w, hw, rfl⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hT w hw]
  have hpos : ∀ w ∈ T, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hle : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal ^ finrank F L := by
    refine Nat.le_of_dvd
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _) ?_
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_prod, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at this
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

open Classical in
noncomputable def primes_above (L : Type) [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  if h : {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite then h.toFinset else ∅

omit [NumberField F] in
theorem mem_primes_above_iff {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ primes_above L S ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  simp [primes_above, finite_primes_above_1 S]

omit [NumberField F] in
private theorem below_not_mem_of_not_above {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ primes_above L S) : combine_projector_height_bounds w ∉ S :=
  fun h => hw (mem_primes_above_iff.mpr ⟨combine_projector_height_bounds w, h, rfl⟩)

theorem prime_weight_above_le (S : Finset (HeightOneSpectrum (𝓞 F))) :
    finite_prime_weight (primes_above L S) ≤ finite_prime_weight S := by
  classical
  have key : ∑ w ∈ primes_above L S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    have hmaps : ∀ w ∈ primes_above L S,
        w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) ∈ S.image (·.asIdeal) := by
      intro w hw
      obtain ⟨v, wed_100, h⟩ := mem_primes_above_iff.mp hw
      exact Finset.mem_image.mpr ⟨v, wed_100, h.symm⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    exact Finset.sum_le_sum fun v _ =>
      sum_log_norm_le _ v fun w hw => (Finset.mem_filter.mp hw).2
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have local_measure_eq : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hL : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← finrank_mul_finrank ℚ F L]
    push_cast
    rfl
  unfold finite_prime_weight
  rw [hL, div_le_div_iff₀ (mul_pos hF local_measure_eq) hF]
  nlinarith [key]

theorem is_integral_outside.prime_support_algebra_map {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : is_integral_outside S x) : is_integral_outside (primes_above L S) (algebraMap F L x) := by
  intro w hw
  rw [valuation_algebra_map_1]
  exact pow_le_one₀ zero_le (h _ (below_not_mem_of_not_above hw))

theorem integral_outside_places.prime_support_algebra_map {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : integral_outside_places S x) : integral_outside_places (primes_above L S) (algebraMap F L x) := by
  refine ⟨(map_ne_zero _).mpr h.1, fun w hw => ?_⟩
  rw [valuation_algebra_map_1, h.2 _ (below_not_mem_of_not_above hw), one_pow]

theorem height_one_prime_support_condition.prime_support_algebra_map {S : Finset (HeightOneSpectrum (𝓞 F))} {r : ℕ} {x : F}
    (h : height_one_prime_support_condition S r x) : height_one_prime_support_condition (primes_above L S) r (algebraMap F L x) := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := h _ (below_not_mem_of_not_above hw)
  refine ⟨Algebra.algebraMap F L y, (map_ne_zero _).mpr hy0, ?_⟩
  rw [← map_pow, ← map_div₀, valuation_algebra_map_1, hy, one_pow]

end Corollaries_1
