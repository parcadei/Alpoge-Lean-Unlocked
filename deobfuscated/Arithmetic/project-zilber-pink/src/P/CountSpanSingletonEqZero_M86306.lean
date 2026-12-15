import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma count_span_singleton_eq_count_span {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma count_span_singleton_of_integer {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [count_span_singleton_eq_count_span]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma le_count_span_singleton {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have hlo_136 : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [count_span_singleton_eq_count_span, FractionalIdeal.count_coe F v hlo_136, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hlo_136) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma count_span_singleton_mul {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma count_span_singleton_eq_zero_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := le_count_span_singleton v 1 x hx
  rw [pow_one] at h1
  have h0 := count_span_singleton_of_integer v x
  rw [h1]
  push_cast
  omega

theorem count_span_singleton_eq_zero {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ prime_congruence_subgroup F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have eva_108 : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have h_loc_12323 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := count_span_singleton_mul v (b : F) (y : F) b.ne_zero (h_loc_12323 y (eva_108 y hy))
      rw [hxy, (count_span_singleton_eq_zero_iff v x (eva_108 x hx)).mpr hx,
        (count_span_singleton_eq_zero_iff v y (eva_108 y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, count_span_singleton_mul v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have has_matrix_derivative_at_ratio : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have h_loc_10630 : (d : F) ≠ 0 := h_loc_12323 d has_matrix_derivative_at_ratio
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have form_nonneg_of_mem : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero h_loc_10630 this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (count_span_singleton_of_integer v d)).symm⟩
    have uniform_point_valuation_bound : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, count_span_singleton_mul v _ _ a.ne_zero h_loc_10630, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (le_count_span_singleton v e d has_matrix_derivative_at_ratio).mpr he.ge
    have h_loc_19328 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (le_count_span_singleton v (e + 1) d has_matrix_derivative_at_ratio).mp h'
      rw [he] at this
      push_cast at this
      omega
    have h_le_6114 : n ∈ v.asIdeal ^ e := (le_count_span_singleton v e n form_nonneg_of_mem).mpr uniform_point_valuation_bound.ge
    obtain ⟨J, blo_104⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply h_loc_19328
      rw [← Ideal.dvd_span_singleton, blo_104, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, h_le_870, h_loc_22316⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := blo_104 ▸ Ideal.mul_mem_mul h_le_6114 h_le_870
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ h_loc_10630
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := eva_108 y h_loc_22316
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (h_loc_12323 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← count_span_singleton_eq_zero_iff v x hx0, ← hay, count_span_singleton_mul v _ _ a.ne_zero (h_loc_12323 y hy0), h,
        (count_span_singleton_eq_zero_iff v y hy0).mpr h_loc_22316, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, h_loc_22316, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
