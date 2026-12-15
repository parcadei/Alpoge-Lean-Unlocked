module
public import P.WittCoordinateRelations_M53833
public import P.RegularOnSmul_M93059

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual NumberField IsDedekindDomain Module Neron_1
open scoped NNReal ENNReal nonZeroDivisors

namespace affine_model_ideal_condition

theorem valuation_le_of_embedding_le {L : Type} [Field L] [NumberField L] {a : L →+* base_field} {s : AbsoluteValueExtensionPoint}
    {w : HeightOneSpectrum (𝓞 L)} (hs : s.UniformSectionFrameBounds a w) {x y : L} (h : s.v (a x) ≤ s.v (a y)) :
    w.valuation L x ≤ w.valuation L y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have : s.v (a x) = 0 := le_antisymm (by simpa using h) zero_le'
      simpa using this
    simp [hx]
  · have hy' : 0 < s.v (a y) := zero_lt_iff.2 (by simpa using hy)
    have hwy : 0 < w.valuation L y := zero_lt_iff.2 (by simpa using hy)
    have h1 : s.v (a (x / y)) ≤ 1 := by rw [map_div₀, map_div₀]; exact (div_le_one₀ hy').2 h
    have h2 := (hs (x / y)).1 h1
    rwa [map_div₀, div_le_one₀ hwy] at h2

theorem le_of_mul_le_one_le_mul {x y : ℝ≥0} {N : ℝ≥0∞} (h1 : 1 ≤ (y : ℝ≥0∞) * N) (h2 : (x : ℝ≥0∞) * N ≤ 1) : x ≤ y := by
  have lie_103 : N ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact absurd h1 (by norm_num)
  by_cases h_loc_18819 : N = ⊤
  · subst h_loc_18819
    have hx : (x : ℝ≥0∞) = 0 := by
      by_contra eva_108
      rw [ENNReal.mul_top eva_108] at h2
      exact absurd h2 (by simp)
    rw [ENNReal.coe_eq_zero] at hx
    rw [hx]
    exact zero_le'
  · lift N to ℝ≥0 using h_loc_18819 with n
    have h := h2.trans h1
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 (by simpa using lie_103))

theorem mem_of_local_valuation_bounds {L' : Type} [Field L'] [NumberField L'] {T : FractionalIdeal (𝓞 L')⁰ L'}
    (hT : T ≠ 0) {x : L'}
    (h : ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ≤ w.valuation L' z) : x ∈ T := by
  have key : ∀ u ∈ T⁻¹, x * u ∈ (1 : FractionalIdeal (𝓞 L')⁰ L') := by
    intro u hu
    have com_102 : ∀ w : HeightOneSpectrum (𝓞 L'), w.valuation L' (x * u) ≤ 1 := by
      intro w
      obtain ⟨z, hz, hxz⟩ := h w
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hT).mp hu z hz)
      calc w.valuation L' (x * u) = w.valuation L' x * w.valuation L' u := map_mul _ _ _
        _ ≤ w.valuation L' z * w.valuation L' u := by gcongr
        _ = w.valuation L' (u * z) := by rw [map_mul, mul_comm]
        _ ≤ 1 := hr ▸ w.valuation_le_one r
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L') L' _ com_102
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  have hle : FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro i hi u hu
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp (key u hu)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r * r', by rw [smul_mul_assoc, ← hr', Algebra.smul_def, map_mul]⟩
  have h_loc_6446 : FractionalIdeal.spanSingleton (𝓞 L')⁰ x ≤ T :=
    calc FractionalIdeal.spanSingleton (𝓞 L')⁰ x = FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ * T := by
          rw [mul_assoc, inv_mul_cancel₀ hT, mul_one]
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp h_loc_6446

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem exists_fractional_ideal_extension {J : FractionalIdeal (𝓞 L)⁰ L} (blo_104 : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧
      (∀ T : FractionalIdeal (𝓞 L')⁰ L', (∀ d ∈ J, algebraMap L L' d ∈ T) → J' ≤ T) ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, h_loc_2793⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply blo_104
    rw [h_loc_2793, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_ne_zero_72 : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  have hst : ∀ t : 𝓞 L, algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') t) =
      algebraMap L L' (algebraMap (𝓞 L) L t) := fun t => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_ne_zero_72)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro T hT
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hj
    rw [smul_mul_assoc]
    refine (T : Submodule (𝓞 L') L').smul_mem r ?_
    refine Submodule.span_induction
      (p := fun y _ => algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' y ∈ T) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t, ht, rfl⟩
      rw [hst, ← map_mul]
      refine hT _ ?_
      rw [h_loc_2793]
      exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · rw [map_zero, mul_zero]
      exact (T : Submodule (𝓞 L') L').zero_mem
    · intro x y _ _ hx hy
      rw [map_add, mul_add]
      exact (T : Submodule (𝓞 L') L').add_mem hx hy
    · intro c x _ hx
      have e : algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' (c • x) =
          c • (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' x) := by
        rw [smul_eq_mul, map_mul, Algebra.smul_def]
        ring
      rw [e]
      exact (T : Submodule (𝓞 L') L').smul_mem c hx
  · rw [h_loc_2793, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      Neron_1.dedekind_ideal_estimate.finrank_ring_of_integers]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [Neron_1.dedekind_ideal_estimate.abs_norm_tower, mul_pow]
    norm_cast

end affine_model_ideal_condition

open affine_model_ideal_condition in
public theorem dedekind_ring_condition : ring_condition_9 := by
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m 𝔞 H depth_mul_dist_le noe_100 hst
  classical
  obtain ⟨L₁, _, _, a₀, hm⟩ := hst
  obtain ⟨a₁, ha₁⟩ := (hF.dual_extends_number_field_embedding L a).2.2.2 L₁ a₀
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hψ₁⟩ := (hF.discriminant_and_growth_bounds L K F a ψ nonvanishing_on_closed_ball_of_frequently).2 L₁ a₀ a₁ ha₁
  obtain ⟨ψ₁, h_loc_1142, h_arg_7464, -⟩ := hψ₁ K₁ hK₁
  obtain ⟨I', h_loc_1277, h_arg_1903, h_arg_3064⟩ := hm L₁ K₁ (RingHom.id L₁) (by rw [RingHom.id_comp]; exact hK₁)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ e, ψ₁ (algebraMap K K₁ e) = ψ e := fun e => congrArg (· e) h_arg_7464
  have hbasis : Dua_100 L₁ (algebraMap K K₁ ∘ fun j => (m.coord j : K)) := by
    rw [(hF.dual_integral_subgroup_condition L₁ K₁ F a₁ ψ₁ h_loc_1142 g 0 _).1]
    have h := (hF.dual_integral_subgroup_condition L K F a ψ nonvanishing_on_closed_ball_of_frequently g 0 (fun j => (m.coord j : K))).1.mp ((hF.dual_additive_lattice_condition L K g).1 m).1
    convert h using 1
    funext j
    simp [exists_ad_nilpotent_eigenvector_of_row_pairings]
  have hN := hF.dual_dedekind_property L₁ K₁ F a₁ ψ₁ h_loc_1142 g (algebraMap K K₁ m.coeff)
    (algebraMap K K₁ ∘ fun j => (m.coord j : K)) I' hbasis h_loc_1277 (by rw [h_arg_1903]; rfl)
  have hmem : ∀ c ∈ 𝔞, a₀ c ∈ I' := by
    intro c hc
    refine mem_of_local_valuation_bounds h_loc_1277 fun w => ?_
    obtain ⟨s, hs⟩ := (hF.dual_extends_number_field_embedding L₁ a₁).1 w
    obtain ⟨c', hc', h1⟩ := hN s
    simp only [Function.comp_def, exists_ad_nilpotent_eigenvector_of_row_pairings] at h1
    refine ⟨c', hc', valuation_le_of_embedding_le hs ?_⟩
    rw [← RingHom.comp_apply a₁ a₀, ha₁]
    exact le_of_mul_le_one_le_mul h1 (noe_100 c hc s)
  obtain ⟨e, he, five_dimensional_bracket⟩ := I'.isFractional
  have eva_108 : e ≠ 0 := nonZeroDivisors.ne_zero he
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {e}))
  have form_nonneg_of_mem : Ideal.absNorm (Ideal.span {e}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.2 (by simpa using eva_108)
  have h_loc_19293 : IsFractional (𝓞 L)⁰ (𝔞 : Submodule (𝓞 L) L) := by
    refine ⟨(Ideal.absNorm (Ideal.span {e}) : 𝓞 L), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast form_nonneg_of_mem),
      fun c hc => ?_⟩
    obtain ⟨r, hr⟩ := five_dimensional_bracket _ (hmem c hc)
    have hint : IsIntegral ℤ (a₀ ((Ideal.absNorm (Ideal.span {e}) : L) * c)) := by
      rw [map_mul, map_natCast]
      have : (Ideal.absNorm (Ideal.span {e}) : L₁) * a₀ c = algebraMap (𝓞 L₁) L₁ (e' * r) := by
        rw [map_mul, hr, Algebra.smul_def, ← mul_assoc, ← map_mul, lie_bracket_eq_zero_of_ne, map_natCast]
      rw [this]
      exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 L₁)).2 ⟨e' * r, rfl⟩
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).1
      ((isIntegral_algHom_iff a₀.toIntAlgHom a₀.injective).1 hint)
    exact ⟨y, by rw [hy, Algebra.smul_def, map_natCast]⟩
  set I : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔞, h_loc_19293⟩ with h_arg_6165
  have hI0 : I ≠ 0 := by
    intro h
    apply depth_mul_dist_le
    simpa [h_arg_6165] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  letI : Algebra L L₁ := a₀.toAlgebra
  obtain ⟨J', h_ne_zero_1191, h_arg_1605, h_arg_11655⟩ := exists_fractional_ideal_extension (L' := L₁) hI0
  have hle := Neron_1.dedekind_ideal_estimate.fractional_ideal_norm_antitone h_ne_zero_1191 (h_arg_1605 I' fun d hd => hmem d hd)
  have h_lt_314 : (0 : ℝ) < ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
  have h_loc_14928 : (0 : ℝ) < ((FractionalIdeal.absNorm I' : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I' ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr h_loc_1277
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I') (Ne.symm h0)
  have exh_100 : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) ≤
      finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← h_arg_11655]
    exact Real.log_le_log h_loc_14928 (by exact_mod_cast hle)
  have hD : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hme_113 : (0 : ℝ) < finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hfin : (finrank ℚ L₁ : ℝ) = finrank ℚ L * finrank L L₁ := by
    rw [← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  have key : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) / finrank ℚ L₁ ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / finrank ℚ L := by
    rw [hfin, div_le_div_iff₀ (mul_pos hD hme_113) hD]
    calc Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) * finrank ℚ L
        ≤ finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * finrank ℚ L :=
          mul_le_mul_of_nonneg_right exh_100 hD.le
      _ = Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * (finrank ℚ L * finrank L L₁) := by ring
  beta_reduce at h_arg_3064
  linarith

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
