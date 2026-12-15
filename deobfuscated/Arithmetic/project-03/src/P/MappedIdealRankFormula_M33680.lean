module
public import P.GaloisExtensionCondition_M27534

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module

attribute [local instance] FractionRing.liftAlgebra in
private theorem abs_norm_map_eq_pow_finrank_1 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

private theorem mapped_ideal_rank_formula (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, abs_norm_map_eq_pow_finrank_1,
    map_prod]

theorem galois_integer_ring_property : galois_action_condition := by
  intro hdvd F L _ _ _ _ _ _ S hS h_loc_2301
  have height_ratio_le := map_dvd Ideal.absNorm (hdvd F L S h_loc_2301)
  rw [mapped_ideal_rank_formula] at height_ratio_le
  have hn : 0 < finrank F L := finrank_pos
  have hw : ∀ w ∈ S, (Ideal.absNorm w : ℝ) ≠ 0 := fun w h_loc_23872 ↦ by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (hS w h_loc_23872))
  have height_bound_prod : (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hw
  have hpos : (0 : ℝ) < finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
      finrank F L := by
    have : (0 : ℝ) < finrank F L := by exact_mod_cast hn
    positivity
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) ≤
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) height_ratio_le
    exact_mod_cast this
  calc Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      ≤ Real.log (finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
          finrank F L) := Real.log_le_log hD hle
    _ = finrank ℚ L * Real.log (finrank F L) +
          finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ height_bound_prod), Real.log_pow, Real.log_pow,
        Real.log_prod hw]

end w_arith.AbelianHeights_1
