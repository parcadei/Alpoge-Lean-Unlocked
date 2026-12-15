module
public import Mathlib

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace com_125.Field

variable (L : Type*) [Field L] [NumberField L]

private theorem abs_norm_span_eq_prod_infinite_places_1 (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) = ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
  rw [prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp only [Int.cast_abs, Rat.cast_abs, Rat.cast_intCast]

private theorem convex_body_volume_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, π ≠ 0 ∧ ∀ w : InfinitePlace L,
      w (π : L) < B * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  set M := minkowskiBound L (1 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) with hM
  have h_ne_4 : M ≠ ⊤ := (minkowskiBound_lt_top L _).ne
  have first_period_eq : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  refine ⟨M.toReal + 1, by linarith, fun 𝔞 depth_mul_dist_le => ?_⟩
  set d := Module.finrank ℚ L with hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := Module.finrank_pos.ne'
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have h_le_1119 : 0 < N := by
    rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr depth_mul_dist_le)
  set B := M.toReal + 1 with hB
  have hB1 : 1 ≤ B := by linarith
  set s := N ^ ((1 : ℝ) / d) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos h_le_1119 _
  have module_condition_of_valuation_and_aut : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow h_le_1119.le has_matrix_derivative_at_ratio]
  set t := B * s with ht
  have exc_101 : 0 < t := mul_pos (by linarith) hs0
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (𝔞 : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr depth_mul_dist_le)
  let f : InfinitePlace L → NNReal := fun _ => t.toNNReal
  have hI : minkowskiBound L I = ENNReal.ofReal N * M := by
    simp only [hM, minkowskiBound]
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis L I,
      volume_fundamentalDomain_fractionalIdealLatticeBasis L 1]
    simp only [I, Units.val_one, Units.val_mk0, FractionalIdeal.absNorm_one,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      hN, mul_assoc]
  have hvol : ENNReal.ofReal (t ^ d) ≤ MeasureTheory.volume (convexBodyLT L f) := by
    rw [convexBodyLT_volume]
    simp only [f]
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq, ← hd, ENNReal.ofReal_pow exc_101.le]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_convexBodyLTFactor L)
  have hlt : minkowskiBound L I < MeasureTheory.volume (convexBodyLT L f) := by
    refine lt_of_lt_of_le ?_ hvol
    rw [hI, ← ENNReal.ofReal_toReal h_ne_4, ← ENNReal.ofReal_mul h_le_1119.le,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have adm_100 : M.toReal < B ^ d := lt_of_lt_of_le (by linarith) (le_self_pow₀ hB1 has_matrix_derivative_at_ratio)
    calc N * M.toReal < N * B ^ d := mul_lt_mul_of_pos_left adm_100 h_le_1119
      _ = t ^ d := by rw [ht, mul_pow, module_condition_of_valuation_and_aut, mul_comm]
  obtain ⟨a, ha, ha0, haw⟩ := exists_ne_zero_mem_ideal_lt L I hlt
  simp only [I, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨π, hπ, rfl⟩ := ha
  refine ⟨π, hπ, ?_, fun w => ?_⟩
  · rintro rfl
    exact ha0 (by simp)
  · have := haw w
    simp only [f, Real.coe_toNNReal _ exc_101.le] at this
    exact this

theorem exists_balanced_ideal_representatives :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ π ∈ 𝔞, π ≠ 0 ∧
        (∀ σ : L →+* ℂ,
          c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
          ‖σ (π : L)‖ ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
        ∃ 𝔪 : Ideal (𝓞 L), Ideal.span {π} = 𝔞 * 𝔪 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ C ∧
          𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} := by
  classical
  obtain ⟨B, hB1, hB⟩ := convex_body_volume_bound L
  set d := Module.finrank ℚ L with hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := Module.finrank_pos.ne'
  have hB0 : 0 < B := by linarith
  have h_le_2249 : 0 < B ^ d := pow_pos hB0 d
  have h_le_5974 : B ≤ B ^ d := le_self_pow₀ hB1 has_matrix_derivative_at_ratio
  refine ⟨1 / B ^ d, B ^ d, by positivity, h_le_2249, fun 𝔞 depth_mul_dist_le => ?_⟩
  obtain ⟨π, hπ, uniformizer_ne_zero_1, h_loc_19231⟩ := hB 𝔞 depth_mul_dist_le
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have h_le_1119 : 0 < N := by
    rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr depth_mul_dist_le)
  set s := N ^ ((1 : ℝ) / d) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos h_le_1119 _
  have module_condition_of_valuation_and_aut : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow h_le_1119.le has_matrix_derivative_at_ratio]
  set t := B * s with ht
  have exc_101 : 0 < t := mul_pos hB0 hs0
  have htd : t ^ d = B ^ d * N := by rw [ht, mul_pow, module_condition_of_valuation_and_aut]
  have hP := abs_norm_span_eq_prod_infinite_places_1 L π
  have hnn : ∀ (w : InfinitePlace L) (x : L), 0 ≤ w x := fun w x => AbsoluteValue.nonneg _ x
  have hT : ∏ w : InfinitePlace L, t ^ mult w = t ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hle_118 : ∏ w : InfinitePlace L, w (π : L) ^ mult w ≤ t ^ d := by
    rw [← hT]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hnn _ _) _)
      (fun w _ => pow_le_pow_left₀ (hnn _ _) (h_loc_19231 w).le _)
  have h_le_4710 : Ideal.span {π} ≤ 𝔞 := (Ideal.span_singleton_le_iff_mem _).mpr hπ
  have h_loc_22273 : Ideal.absNorm (Ideal.span {π}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (by simpa using uniformizer_ne_zero_1)
  have h_loc_86 : N ≤ ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
    rw [← hP, hN]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_loc_22273) (Ideal.absNorm_dvd_absNorm_of_le h_le_4710)
  obtain ⟨𝔪, h_ne_224⟩ := Ideal.dvd_iff_le.mpr h_le_4710
  have hm : (Ideal.absNorm 𝔪 : ℝ) ≤ B ^ d := by
    have h1 : N * Ideal.absNorm 𝔪 ≤ N * B ^ d := by
      calc N * Ideal.absNorm 𝔪 = Ideal.absNorm (Ideal.span {π}) := by
            rw [h_ne_224, map_mul, Nat.cast_mul]
        _ ≤ t ^ d := hP ▸ hle_118
        _ = N * B ^ d := by rw [htd, mul_comm]
    exact le_of_mul_le_mul_left h1 h_le_1119
  have h_loc_13915 : 𝔪 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h_ne_224
    exact uniformizer_ne_zero_1 h_ne_224
  refine ⟨π, hπ, uniformizer_ne_zero_1, fun σ => ⟨?_, ?_⟩, 𝔪, h_ne_224, hm, ?_⟩
  · rw [← InfinitePlace.apply]
    set w := InfinitePlace.mk σ
    by_contra hle
    have hlt := not_le.mp hle
    have hx0 : 0 ≤ w (π : L) := hnn _ _
    have hm0 : mult w ≠ 0 := mult_pos.ne'
    set E := ∏ w' ∈ Finset.univ.erase w, t ^ mult w' with hE
    have h_loc_1940 : 0 < E := Finset.prod_pos (fun _ _ => pow_pos exc_101 _)
    have hQ : ∏ w' ∈ Finset.univ.erase w, w' (π : L) ^ mult w' ≤ E :=
      Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (hnn _ _) _)
        (fun w' _ => pow_le_pow_left₀ (hnn _ _) (h_loc_19231 w').le _)
    have hsplit : t ^ mult w * E = t ^ d := by
      rw [← hT]; exact Finset.mul_prod_erase _ (fun w' => t ^ mult w') (Finset.mem_univ w)
    have hc1 : 1 / B ^ d ≤ 1 := by rw [div_le_one h_le_2249]; exact one_le_pow₀ hB1
    have key : w (π : L) ^ mult w < 1 / B ^ d * s ^ mult w := by
      calc w (π : L) ^ mult w < (1 / B ^ d * s) ^ mult w := pow_lt_pow_left₀ hlt hx0 hm0
        _ = (1 / B ^ d) ^ mult w * s ^ mult w := mul_pow _ _ _
        _ ≤ 1 / B ^ d * s ^ mult w := by
          gcongr; exact pow_le_of_le_one (by positivity) hc1 hm0
    have hsB : s ^ mult w ≤ t ^ mult w :=
      pow_le_pow_left₀ hs0.le (le_mul_of_one_le_left hs0.le hB1) _
    have : N < N := calc
      N ≤ ∏ w' : InfinitePlace L, w' (π : L) ^ mult w' := h_loc_86
      _ = w (π : L) ^ mult w * ∏ w' ∈ Finset.univ.erase w, w' (π : L) ^ mult w' :=
          (Finset.mul_prod_erase _ (fun w' : InfinitePlace L => w' (π : L) ^ mult w')
            (Finset.mem_univ w)).symm
      _ ≤ w (π : L) ^ mult w * E := mul_le_mul_of_nonneg_left hQ (pow_nonneg hx0 _)
      _ < 1 / B ^ d * s ^ mult w * E := mul_lt_mul_of_pos_right key h_loc_1940
      _ ≤ 1 / B ^ d * t ^ mult w * E := by gcongr
      _ = 1 / B ^ d * t ^ d := by rw [mul_assoc, hsplit]
      _ = N := by rw [htd]; field_simp
    exact lt_irrefl _ this
  · rw [← InfinitePlace.apply]
    calc InfinitePlace.mk σ (π : L) ≤ B * s := (h_loc_19231 _).le
      _ ≤ B ^ d * s := mul_le_mul_of_nonneg_right h_le_5974 hs0.le
  · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have hk : Ideal.absNorm 𝔪 ≤ ⌈B ^ d⌉₊ := by
      have := hm.trans (Nat.le_ceil (B ^ d))
      exact_mod_cast this
    obtain ⟨q, hq⟩ := Nat.dvd_factorial
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h_loc_13915)) hk
    rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔪)

end com_125.Field
