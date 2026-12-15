module
public import P.LogHeightBaseChange_M06849

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_estimate

open NumberField IsDedekindDomain Module Height
open scoped nonZeroDivisors

section Ideals

variable {L' : Type} [Field L'] [NumberField L']

theorem fractional_ideal_norm_antitone {I T : FractionalIdeal (𝓞 L')⁰ L'} (hI : I ≠ 0) (h_le_1328 : I ≤ T) :
    FractionalIdeal.absNorm T ≤ FractionalIdeal.absNorm I := by
  have hT : T ≠ 0 := by
    rintro rfl
    exact hI (FractionalIdeal.le_zero_iff.mp h_le_1328)
  have hle : T⁻¹ * I ≤ 1 :=
    calc T⁻¹ * I ≤ T⁻¹ * T := by gcongr
      _ = 1 := inv_mul_cancel₀ hT
  obtain ⟨P₀, hP₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hI' : I = T * (P₀ : FractionalIdeal (𝓞 L')⁰ L') := by
    rw [hP₀, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  have hP0 : P₀ ≠ ⊥ := by
    rintro rfl
    apply hI
    rw [hI', FractionalIdeal.coeIdeal_bot, mul_zero]
  rw [hI', map_mul, FractionalIdeal.coeIdeal_absNorm]
  have h1 : (1 : ℚ) ≤ (Ideal.absNorm P₀ : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hP0)
  nlinarith [FractionalIdeal.absNorm_nonneg T]

theorem mem_fractional_ideal_of_valuation_le {J : FractionalIdeal (𝓞 L')⁰ L'} (blo_104 : J ≠ 0) {x c : L'} (hx : x ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ J, w.valuation L' (c * x) ≤ w.valuation L' z ^ 2) :
    c ∈ (FractionalIdeal.spanSingleton (𝓞 L')⁰ x)⁻¹ * (J * J) := by
  set T := (FractionalIdeal.spanSingleton (𝓞 L')⁰ x)⁻¹ * (J * J) with h_arg_14208
  have hx' : FractionalIdeal.spanSingleton (𝓞 L')⁰ x ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hT : T ≠ 0 := mul_ne_zero (inv_ne_zero hx') (mul_ne_zero blo_104 blo_104)
  have h_loc_21124 : T⁻¹ = FractionalIdeal.spanSingleton (𝓞 L')⁰ x * (J⁻¹ * J⁻¹) := by
    rw [h_arg_14208, mul_inv, inv_inv, mul_inv]
  have key : ∀ u ∈ T⁻¹, c * u ∈ (1 : FractionalIdeal (𝓞 L')⁰ L') := by
    intro u hu
    rw [h_loc_21124, FractionalIdeal.mem_singleton_mul] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have com_102 : ∀ w : HeightOneSpectrum (𝓞 L'), w.valuation L' (c * (x * u')) ≤ 1 := by
      intro w
      obtain ⟨z, hz, hcz⟩ := h w
      refine FractionalIdeal.mul_induction_on (C := fun u' => w.valuation L' (c * (x * u')) ≤ 1) hu' ?_ ?_
      · intro t ht t' ht'
        obtain ⟨r₁, hr₁⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff blo_104).mp ht z hz)
        obtain ⟨r₂, hr₂⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff blo_104).mp ht' z hz)
        have v₁ : w.valuation L' (t * z) ≤ 1 := hr₁ ▸ w.valuation_le_one r₁
        have v₂ : w.valuation L' (t' * z) ≤ 1 := hr₂ ▸ w.valuation_le_one r₂
        calc w.valuation L' (c * (x * (t * t')))
            = w.valuation L' (c * x) * (w.valuation L' t * w.valuation L' t') := by
              simp only [map_mul, mul_assoc]
          _ ≤ w.valuation L' z ^ 2 * (w.valuation L' t * w.valuation L' t') := by gcongr
          _ = w.valuation L' (t * z) * w.valuation L' (t' * z) := by
              rw [map_mul, map_mul, pow_two]; ac_rfl
          _ ≤ 1 := mul_le_one' v₁ v₂
      · intro u₁ finite_index_system_data h₁ h₂
        rw [mul_add, mul_add]
        exact ((w.valuation L').map_add _ _).trans (max_le h₁ h₂)
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L') L' _ com_102
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  have hle : FractionalIdeal.spanSingleton (𝓞 L')⁰ c * T⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro i hi u hu
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp (key u hu)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r * r', by rw [smul_mul_assoc, ← hr', Algebra.smul_def, map_mul]⟩
  have h_loc_6340 : FractionalIdeal.spanSingleton (𝓞 L')⁰ c ≤ T :=
    calc FractionalIdeal.spanSingleton (𝓞 L')⁰ c = FractionalIdeal.spanSingleton (𝓞 L')⁰ c * T⁻¹ * T := by
          rw [mul_assoc, inv_mul_cancel₀ hT, mul_one]
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp h_loc_6340

end Ideals

section number_field_zeta_condition

variable {L : Type} [Field L] [NumberField L]

theorem zero_lt_sup_embedding_norm {ι : Type*} [Finite ι] {y : ι → L} (hy : y ≠ 0) (s : L →+* ℂ) : 0 < ⨆ i, ‖s (y i)‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero s).mpr hi)) (Finite.le_ciSup_of_le i le_rfl)

theorem log_abs_norm_eq_sum_embeddings {z : L} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℚ z : ℚ) : ℝ)| = ∑ s : L →+* ℂ, Real.log ‖s z‖ := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, w_arith.AnalyticHypotheses.prod_pow_mult_eq_prod_embeddings (fun v => v z),
    Real.log_prod fun s _ => ?_]
  · rfl
  · exact (norm_pos_iff.mpr ((map_ne_zero s).mpr hz)).ne'

theorem log_span_norm_eq_sum_sub_height {ι : Type*} [Fintype ι] {y : ι → 𝓞 L} (hy : y ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span (Set.range y))) =
      ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) - logHeight (fun i => (y i : L)) := by
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have h₁ := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have lie_103 : ((Ideal.absNorm (Ideal.span (Set.range y)) : ℕ) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one h₁
  have hF0 := right_ne_zero_of_mul_eq_one h₁
  have exh_100 : Real.log (Ideal.absNorm (Ideal.span (Set.range y))) +
      Real.log (∏ᶠ v : FinitePlace L, ⨆ i, v (y i)) = 0 := by
    rw [← Real.log_mul lie_103 hF0, h₁, Real.log_one]
  have hpos : ∀ v : InfinitePlace L, 0 < ⨆ i, v (y i : L) := fun v => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyL
    exact lt_of_lt_of_le (v.pos_iff.mpr hi) (Finite.le_ciSup_of_le i le_rfl)
  have h_loc_1904 : Real.log (∏ v : InfinitePlace L, (⨆ i, v (y i : L)) ^ v.mult) =
      ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [w_arith.AnalyticHypotheses.prod_pow_mult_eq_prod_embeddings (fun v => ⨆ i, v (y i : L)), Real.log_prod fun s _ => ?_]
    · rfl
    · exact (zero_lt_sup_embedding_norm hyL s).ne'
  have h_ne_zero_861 : (∏ v : InfinitePlace L, (⨆ i, v (y i : L)) ^ v.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpos v).ne'
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hyL, Real.log_mul h_ne_zero_861 hF0, h_loc_1904]
  linarith

end number_field_zeta_condition

section Extension

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem finrank_ring_of_integers : finrank (𝓞 L) (𝓞 L') = finrank L L' := by
  have h₁ := Module.finrank_mul_finrank' (R := ℤ) (S := 𝓞 L) (𝓞 L')
  have h₂ := Module.finrank_mul_finrank ℚ L L'
  rw [RingOfIntegers.rank, RingOfIntegers.rank, ← h₂] at h₁
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h₁

theorem abs_norm_tower (x : L) :
    |((Algebra.norm ℚ (algebraMap L L' x) : ℚ) : ℝ)| = |((Algebra.norm ℚ x : ℚ) : ℝ)| ^ finrank L L' := by
  rw [← Rat.cast_abs, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.prod_eq_abs_norm,
    ← w_arith.AnalyticHypotheses.prod_infinite_places_comap (fun v => v x)]
  simp only [InfinitePlace.comap_apply]

theorem exists_coordinate_valuation_bound_1 {ι : Type*} [Fintype ι] {y : ι → 𝓞 L} (hy : y ≠ 0) {x : L} (hx : x ≠ 0)
    (M : Submodule (𝓞 L') L') (first_period_eq : M ≠ ⊥)
    (hM : ∀ c ∈ M, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' x) ≤ w.valuation L' (algebraMap L L' (y i)) ^ 2) :
    ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Submodule (𝓞 L') L') = M ∧
      finrank L L' * (2 * Real.log (Ideal.absNorm (Ideal.span (Set.range y))) -
        Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)|) ≤ Real.log (FractionalIdeal.absNorm I) := by
  set J : FractionalIdeal (𝓞 L')⁰ L' :=
    ↑((Ideal.span (Set.range y)).map (algebraMap (𝓞 L) (𝓞 L'))) with h_loc_2352
  have hlo_136 : Ideal.span (Set.range y) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    intro h
    exact hi (Ideal.span_eq_bot.mp h (y i) ⟨i, rfl⟩)
  have blo_104 : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr
    ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr hlo_136)
  have h_le_870 : ∀ i, algebraMap L L' (y i) ∈ J := fun i => (FractionalIdeal.mem_coeIdeal _).mpr
    ⟨algebraMap (𝓞 L) (𝓞 L') (y i), Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩), rfl⟩
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).mpr hx
  set T := (FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' x))⁻¹ * (J * J) with h_arg_14208
  have h_loc_11725 : M ≤ (T : Submodule (𝓞 L') L') := fun c hc =>
    mem_fractional_ideal_of_valuation_le blo_104 hx' fun w => let ⟨i, hi⟩ := hM c hc w; ⟨_, h_le_870 i, hi⟩
  set I : FractionalIdeal (𝓞 L')⁰ L' := ⟨M, FractionalIdeal.isFractional_of_le h_loc_11725⟩ with h_arg_6165
  have hI0 : I ≠ 0 := by
    intro h
    apply first_period_eq
    simpa [h_arg_6165] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  have hle := fractional_ideal_norm_antitone hI0 (fun c hc => h_loc_11725 hc)
  have h_loc_8441 : FractionalIdeal.absNorm J = (Ideal.absNorm (Ideal.span (Set.range y)) : ℚ) ^ finrank L L' := by
    rw [h_loc_2352, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap, finrank_ring_of_integers]
    push_cast
    rfl
  have h_loc_17465 : FractionalIdeal.absNorm T =
      |Algebra.norm ℚ (algebraMap L L' x)|⁻¹ * (FractionalIdeal.absNorm J * FractionalIdeal.absNorm J) := by
    rw [h_arg_14208, map_mul, map_inv₀, map_mul, FractionalIdeal.absNorm_span_singleton]
  have h_loc_5734 : (0 : ℝ) < Ideal.absNorm (Ideal.span (Set.range y)) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hlo_136)
  have hnx : (0 : ℝ) < |((Algebra.norm ℚ x : ℚ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast (Algebra.norm_ne_zero_iff).mpr hx)
  have hT : ((FractionalIdeal.absNorm T : ℚ) : ℝ) =
      (|((Algebra.norm ℚ x : ℚ) : ℝ)| ^ finrank L L')⁻¹ *
        ((Ideal.absNorm (Ideal.span (Set.range y)) : ℝ) ^ finrank L L' *
          (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ) ^ finrank L L') := by
    rw [h_loc_17465, h_loc_8441]
    push_cast
    rw [abs_norm_tower x]
  have h_loc_18580 : (0 : ℝ) < ((FractionalIdeal.absNorm T : ℚ) : ℝ) := by
    rw [hT]
    exact mul_pos (inv_pos.mpr (pow_pos hnx _)) (mul_pos (pow_pos h_loc_5734 _) (pow_pos h_loc_5734 _))
  have h_loc_3903 : Real.log ((FractionalIdeal.absNorm T : ℚ) : ℝ) = finrank L L' *
      (2 * Real.log (Ideal.absNorm (Ideal.span (Set.range y))) - Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)|) := by
    rw [hT, Real.log_mul (inv_pos.mpr (pow_pos hnx _)).ne' (mul_pos (pow_pos h_loc_5734 _) (pow_pos h_loc_5734 _)).ne',
      Real.log_inv, Real.log_mul (pow_pos h_loc_5734 _).ne' (pow_pos h_loc_5734 _).ne', Real.log_pow, Real.log_pow]
    ring
  rw [← h_loc_3903]
  exact Real.log_le_log h_loc_18580 (by exact_mod_cast hle)

end Extension

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_estimate
