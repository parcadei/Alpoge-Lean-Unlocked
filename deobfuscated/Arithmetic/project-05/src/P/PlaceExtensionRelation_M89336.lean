module
public import P.GaloisDescentCondition_M59555
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev prime_stabilizer : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev base_intermediate_field : IntermediateField ℚ L := FixedPoints.intermediateField (prime_stabilizer w)

instance : IsGaloisGroup (prime_stabilizer w) (𝓞 (base_intermediate_field w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (prime_stabilizer w) (𝓞 (base_intermediate_field w)) (𝓞 L) (base_intermediate_field w) L

def restrict_height_one_prime (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (restrict_height_one_prime w A).asIdeal := ⟨rfl⟩

theorem stabilizer_preserves_valuation_subring (g : L ≃ₐ[ℚ] L) (hg : g ∈ prime_stabilizer w) : preserves_valuation_subring w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have wed_100 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, wed_100, mul_one] at hlt
  exact hlt

theorem place_extension_relation {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    valuation_pow_degree_le_of_total_degree_le w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [valuation_pow_degree_le_of_total_degree_le, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem under_eq_span_prime (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem valuation_exponent_eq_ramification_idx (q : ℕ) (h : Over w q) :
    valuation_pow_degree_le_of_total_degree_le w (q : L) = ((restrict_height_one_prime w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have com_102 : (restrict_height_one_prime w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (under_eq_span_prime w q h)
  have := place_extension_relation w (restrict_height_one_prime w ℤ) (q : ℚ)
  rw [map_natCast, com_102, WithZero.log_exp] at this
  rw [this]
  ring

theorem ramification_idx_eq_stabilizer_card :
    ((restrict_height_one_prime w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (prime_stabilizer w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (restrict_height_one_prime w ℤ).asIdeal w.asIdeal (restrict_height_one_prime w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (restrict_height_one_prime w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (restrict_height_one_prime w ℤ).asIdeal w.asIdeal]

theorem inertia_degree_mul_ramification_eq_card :
    ((restrict_height_one_prime w (𝓞 (base_intermediate_field w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (prime_stabilizer w) := by
  have htop : w.asIdeal.inertia (prime_stabilizer w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (restrict_height_one_prime w (𝓞 (base_intermediate_field w))).asIdeal w.asIdeal
      (restrict_height_one_prime w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (restrict_height_one_prime w (𝓞 (base_intermediate_field w))).asIdeal
      w.asIdeal (prime_stabilizer w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := prime_stabilizer w)
      (restrict_height_one_prime w (𝓞 (base_intermediate_field w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem number_field_galois_property_2 : galois_descent_condition_2 := by
  intro L _ _ _ w q y over_object hfix
  have h_loc_18099 : y ∈ base_intermediate_field w := fun g => hfix g (stabilizer_preserves_valuation_subring w g g.2)
  let x : base_intermediate_field w := ⟨y, h_loc_18099⟩
  let v := restrict_height_one_prime w (𝓞 (base_intermediate_field w))
  have h1 := place_extension_relation w v x
  have h2 := valuation_exponent_eq_ramification_idx w q over_object
  rw [ramification_idx_eq_stabilizer_card, ← inertia_degree_mul_ramification_eq_card] at h2
  have eva_108 : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (base_intermediate_field w) x), ?_⟩
  have hy : algebraMap (base_intermediate_field w) L x = y := rfl
  rw [exists_invariant_of_bounded_degree, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ eva_108]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
