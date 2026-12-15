module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups

private lemma primitive_twelfth_root_relation {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 12) : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
  have h12 : ζ ^ 12 = 1 := hζ.pow_eq_one
  have abv_100 : ζ ^ 6 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h4 : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h_ne_zero_575 : ζ ^ 6 + 1 = 0 := by
    have : (ζ ^ 6 - 1) * (ζ ^ 6 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) abv_100
    · exact h
  have h2 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination (ζ ^ 2 - 1) * h
  have : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination h_ne_zero_575
  exact (mul_eq_zero.mp this).resolve_left h2

private lemma different_norm_sq_le {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ 12)
    (hgen : Algebra.adjoin K {ζ} = ⊤) :
    Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2 ≤ 12 ^ finrank ℚ L := by
  let x : 𝓞 L := ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have h_loc_21660 : algebraMap (𝓞 L) L x = ζ := rfl
  have hxq : x ^ 4 - x ^ 2 + 1 = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_add, map_sub, map_pow, map_one, map_zero, h_loc_21660]
    exact primitive_twelfth_root_relation hζ
  have hx12 : x ^ 12 = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_pow, map_one, h_loc_21660]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 K) x := IsIntegralClosure.isIntegral (𝓞 K) L x
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint
    (p := (X ^ 4 - X ^ 2 + 1 : (𝓞 K)[X])) (by simp [hxq])
  set δ := aeval x (derivative (minpoly (𝓞 K) x)) with hδ
  have height_bound_prod : δ * aeval x g = 4 * x ^ 3 - 2 * x := by
    have := congr_arg (fun p => aeval x (derivative p)) hg
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at this
    rw [← hδ] at this
    rw [← this]
    simp only [derivative_X_pow, derivative_one, map_sub, map_mul, aeval_X_pow, map_zero,
      map_natCast]
    norm_num
  have hsq : (4 * x ^ 3 - 2 * x) ^ 2 = algebraMap ℤ (𝓞 L) (-12) * x ^ 2 := by
    simp only [map_neg, map_ofNat]
    linear_combination (16 * x ^ 2) * hxq
  have h_le_3333 : Algebra.norm ℤ x ^ 2 = 1 := by
    have h : Algebra.norm ℤ x ^ 12 = 1 := by rw [← map_pow, hx12, map_one]
    exact Int.isUnit_sq (IsUnit.of_pow_eq_one h (by norm_num))
  have h_loc_86 : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ^ 2 = (-12) ^ finrank ℚ L := by
    rw [← map_pow, hsq, map_mul, map_pow, h_le_3333, mul_one, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have h_ne_zero_402 : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ≠ 0 := by
    intro h
    rw [h] at h_loc_86
    exact pow_ne_zero (finrank ℚ L) (by norm_num : (-12 : ℤ) ≠ 0) (by simpa using h_loc_86.symm)
  have hmem : δ ∈ differentIdeal (𝓞 K) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 K) K L x (by rw [h_loc_21660]; exact hgen)
  have hdvd : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∣
      (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs := by
    have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
    rw [Ideal.absNorm_span_singleton] at h1
    refine h1.trans (Int.natAbs_dvd_natAbs.mpr ⟨Algebra.norm ℤ (aeval x g), ?_⟩)
    rw [← map_mul, height_bound_prod]
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h_ne_zero_402) hdvd
  calc Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2
      ≤ (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 12 ^ finrank ℚ L := by
      rw [← Int.natAbs_pow, h_loc_86, Int.natAbs_pow]
      rfl

theorem cyclotomic_discriminant_bound {K : Type} [Field K] [NumberField K] :
    finrank ℚ (CyclotomicField 12 K) ≤ 4 * finrank ℚ K ∧
      |(discr (CyclotomicField 12 K) : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K := by
  set L := CyclotomicField 12 K
  have hζ := IsCyclotomicExtension.zeta_spec 12 K L
  set ζ := IsCyclotomicExtension.zeta 12 K L
  have hgen : Algebra.adjoin K {ζ} = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrel : finrank K L ≤ 4 := by
    rw [(hζ.powerBasis K).finrank, hζ.powerBasis_dim K]
    have scaled_root_bound : aeval ζ (X ^ 4 - X ^ 2 + 1 : K[X]) = 0 := by
      simpa using primitive_twelfth_root_relation hζ
    have eva_108 : (X ^ 4 - X ^ 2 + 1 : K[X]) ≠ 0 := by
      intro h
      have := congr_arg (fun p => coeff p 0) h
      simp at this
    have exists_weighted_homogeneous_monic_relation : (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree = 4 := by compute_degree!
    calc (minpoly K ζ).natDegree ≤ (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd K ζ scaled_root_bound) eva_108
      _ = 4 := exists_weighted_homogeneous_monic_relation
  have h_loc_10053 : finrank ℚ L ≤ 4 * finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ hrel
  refine ⟨h_loc_10053, ?_⟩
  have hD : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ≤ 144 ^ finrank ℚ K := by
    have h := different_norm_sq_le (K := K) hζ hgen
    have h2 : (12 : ℕ) ^ finrank ℚ L ≤ (144 ^ finrank ℚ K) ^ 2 := by
      calc (12 : ℕ) ^ finrank ℚ L ≤ 12 ^ (4 * finrank ℚ K) :=
            Nat.pow_le_pow_right (by norm_num) h_loc_10053
        _ = (144 ^ finrank ℚ K) ^ 2 := by
          rw [pow_mul, ← pow_mul 144, mul_comm, pow_mul]
          norm_num
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp (h.trans h2)
  have hK : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have ten_101 : (discr K).natAbs ^ finrank K L ≤ (discr K).natAbs ^ 4 :=
    Nat.pow_le_pow_right hK hrel
  have log_height_nat_cast_le_finrank_mul : (discr L).natAbs ≤ (discr K).natAbs ^ 4 * 144 ^ finrank ℚ K := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_comm]
    exact Nat.mul_le_mul ten_101 hD
  have h_loc_17422 : ((discr L).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  simpa [Nat.cast_natAbs, Int.cast_abs] using h_loc_17422

end Corollaries_1
