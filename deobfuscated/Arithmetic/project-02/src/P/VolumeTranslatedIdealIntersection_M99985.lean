import P.LatticeCovolumeComparison_M14198
import P.AbsDetMulRightEqMixedNorm_M69927

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w_arith.AllDegreesForm_1

theorem volume_translated_ideal_intersection {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {a : F} (haI : a ∈ I) (ha : a ≠ 0) {s : Set (mixedSpace F)} :
    volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩ fundamentalDomain (latticeBasis F)) *
      ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) ≤ volume s := by
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ a⁻¹ * I with h_loc_2352
  have blo_104 : J ≠ 0 := mul_ne_zero (by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha) hI
  set U : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J blo_104 with h_arg_1752
  set L := mixedEmbedding.idealLattice F U
  set L' : Submodule ℤ (mixedSpace F) := Submodule.span ℤ (Set.range (latticeBasis F))
  set T : Set (mixedSpace F) := (· * mixedEmbedding F a) ⁻¹' s with h_arg_14208
  have h_le_2234 : L' ≤ L := by
    intro x hx
    rw [mem_span_latticeBasis] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [mem_idealLattice]
    refine ⟨(r : F), ?_, rfl⟩
    have hra : (r : F) * a ∈ I := by
      have := Submodule.smul_mem (I : Submodule (𝓞 F) F) r haI
      rwa [Algebra.smul_def] at this
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hra
    rwa [show a⁻¹ * ((r : F) * a) = r by field_simp] at this
  have hsub : {x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ⊆ {y | ∃ l ∈ L, y + l ∈ T} := by
    rintro x ⟨b, hb, hbs⟩
    refine ⟨mixedEmbedding F (a⁻¹ * b), ?_, ?_⟩
    · rw [mem_idealLattice]
      exact ⟨a⁻¹ * b, FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hb, rfl⟩
    · simp only [h_arg_14208, Set.mem_preimage, add_mul, ← map_mul]
      rwa [show a⁻¹ * b * a = b by field_simp, add_comm]
  have hG := ZSpan.isAddFundamentalDomain (latticeBasis F) volume
  have h_diff_80 := fundamentalDomain_idealLattice F U
  have key := sublattice_covolume volume h_le_2234 h_diff_80 hG T
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis] at key
  have hvol := volume_preimage_mul (y := mixedEmbedding F a) (by simpa using ha) s
  have h_exists_25 : (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * mixedEmbedding.norm (mixedEmbedding F a) =
      (FractionalIdeal.absNorm I : ℚ) := by
    rw [norm_eq_norm, h_arg_1752, Units.val_mk0, h_loc_2352, map_mul, FractionalIdeal.absNorm_span_singleton]
    have h1 : |Algebra.norm ℚ a⁻¹| * |Algebra.norm ℚ a| = 1 := by
      rw [← abs_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, abs_one]
    have h_loc_21736 : |(Algebra.norm ℚ a⁻¹ : ℝ)| * |(Algebra.norm ℚ a : ℝ)| = 1 := by exact_mod_cast h1
    push_cast
    linear_combination ((FractionalIdeal.absNorm I : ℚ) : ℝ) * h_loc_21736
  have hg0 : volume (fundamentalDomain (latticeBasis F)) ≠ 0 := by
    rw [volume_fundamentalDomain_latticeBasis]; simp [discr_ne_zero]
  have hgt : volume (fundamentalDomain (latticeBasis F)) ≠ ⊤ := by
    rw [volume_fundamentalDomain_latticeBasis]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.coe_ne_top
  have hnn : 0 ≤ (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  set g := volume (fundamentalDomain (latticeBasis F))
  suffices H : volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
      fundamentalDomain (latticeBasis F)) * ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * g ≤ volume s * g by
    calc _ = _ * g * g⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
      _ ≤ volume s * g * g⁻¹ := by gcongr
      _ = volume s := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
  calc _ = volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
          fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        rw [← h_exists_25, ENNReal.ofReal_mul hnn]; ring
    _ ≤ volume ({y | ∃ l ∈ L, y + l ∈ T} ∩ fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ ≤ volume T * g * ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ = volume s * g := by
        rw [← hvol]; ring

end w_arith.AllDegreesForm_1
