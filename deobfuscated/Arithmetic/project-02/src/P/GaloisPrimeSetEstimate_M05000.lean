import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace absolute_value_of_dedekind

open UniqueFactorizationMonoid

theorem ideal_pow_dvd_iff_le_count {R : Type*} [CommRing R] [IsDedekindDomain R] {P I : Ideal R}
    (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

theorem ideal_map_dvd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem prime_ideal_norm_over_contraction (hloc : AbelianHeights_1.galois_number_field_condition_2) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (P : Ideal (𝓞 L)) (hPprime : P.IsPrime) (h_ne_107 : P ≠ ⊥) (h_loc_23872 : P.under (𝓞 F) ∈ S)
    (hX : Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
      (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥) :
    (normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))).count P + 1 ≤
      (normalizedFactors (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)))).count P := by
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_loc_21112
  have h_ne_23 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime h_ne_107 hPprime).irreducible
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_107
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have form_nonneg_of_mem : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr form_nonneg_of_mem
  have h_irred_28 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (ideal_pow_dvd_iff_le_count h_irred_28 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [ideal_pow_dvd_iff_le_count h_irred_28 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (ideal_pow_dvd_iff_le_count hPirr hY m).mpr le_rfl
  have par_101 : ¬ P ^ (m + 1) ∣ Y := by
    rw [ideal_pow_dvd_iff_le_count hPirr hY]
    omega
  have hnd := hloc F L P h_ne_107 (c + 1) m hnj hm1 par_101
  rw [ideal_pow_dvd_iff_le_count hPirr h_ne_23] at hnd
  have hlo_136 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_loc_21112, hlo_136]
    exact mul_dvd_mul (ideal_map_dvd f hc) (ideal_map_dvd f (Finset.dvd_prod_of_mem _ h_loc_23872))
  have h_loc_7353 := (ideal_pow_dvd_iff_le_count hPirr hX m).mp (hm1.trans hYX)
  omega

theorem galois_prime_set_estimate (hloc : AbelianHeights_1.galois_number_field_condition_2) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (T : Finset (Ideal (𝓞 L)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w)
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S) :
    differentIdeal (𝓞 F) (𝓞 L) * ∏ P ∈ T, P ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) := by
  classical
  set X : Ideal (𝓞 L) := Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
    (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) with h_loc_21112
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ne_23 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have h_mem_420 : ∀ P ∈ T.val, Prime P := fun P hP ↦
    Ideal.prime_of_isPrime (hT P hP).2.1 (hT P hP).1
  have hPi : ∏ P ∈ T, P = T.val.prod := (Finset.prod_val T).symm
  have h_ne_zero_734 : ∏ P ∈ T, P ≠ 0 := by
    rw [hPi]
    exact Multiset.prod_ne_zero_of_prime _ h_mem_420
  have exists_bounded_lattice_generators_1 : normalizedFactors (∏ P ∈ T, P) = T.val := by
    rw [hPi]
    exact normalizedFactors_prod_of_prime h_mem_420
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero h_ne_23 h_ne_zero_734) hX,
    normalizedFactors_mul h_ne_23 h_ne_zero_734, exists_bounded_lattice_generators_1, Multiset.le_iff_count]
  intro P
  rw [Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L)) ∨ P ∈ T
  · obtain ⟨hPp, h_ne_107, h_loc_23872⟩ : P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S := by
      rcases hP with hP | hP
      · have hPprime : Prime P := prime_of_normalized_factor P hP
        have h_ne_107 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have : P.IsPrime := Ideal.isPrime_of_prime hPprime
        refine ⟨this, h_ne_107, ?_⟩
        by_contra h_loc_23872
        have hw : P.under (𝓞 F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_107
        exact dvd_differentIdeal_iff.mp (dvd_of_mem_normalizedFactors hP)
          (hS _ inferInstance hw h_loc_23872 P inferInstance inferInstance)
      · exact hT P hP
    have h1 := prime_ideal_norm_over_contraction hloc F L S P hPp h_ne_107 h_loc_23872 hX
    rw [← h_loc_21112] at h1
    have h2 : T.val.count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup P
    omega
  · simp only [not_or] at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr (by simpa using hP.2)]
    simp

attribute [local instance] FractionRing.liftAlgebra in
theorem abs_norm_map_eq_pow_finrank (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem mapped_ideal_rank_formula (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, abs_norm_map_eq_pow_finrank, map_prod]

end absolute_value_of_dedekind

theorem absolute_value_of_dedekind : arithmetic_absolute_value_condition_2 := by
  intro hloc sums_1 F L _ _ _ _ _ _ S h_finite_95 h_loc_2301
  classical
  have h_finite_10 : (exists_field_extension_of_integral L S).Finite := (sums_1.2.2.1 F L).2.1 S h_finite_95
  set S' : Finset (Ideal (𝓞 F)) := h_finite_95.toFinset.image (fun w ↦ w.maximalIdeal.asIdeal)
    with hS'
  set T : Finset (Ideal (𝓞 L)) := h_finite_10.toFinset.image (fun v ↦ v.maximalIdeal.asIdeal)
    with hT
  have hunr : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw eva_108 hnot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨w, hw, eva_108⟩
    have wed_100 : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
    have hmem : FinitePlace.mk v ∉ S := fun h ↦
      hnot (Finset.mem_image.mpr ⟨_, h_finite_95.mem_toFinset.mpr h, by rw [wed_100]⟩)
    have := h_loc_2301 _ hmem
    rwa [wed_100] at this
  have h_mem_894 : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S' := by
    intro P hP
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, hvw⟩ := h_finite_10.mem_toFinset.mp wed_100
    refine ⟨v.maximalIdeal.isPrime, v.maximalIdeal.ne_bot, ?_⟩
    rw [hvw]
    exact Finset.mem_image.mpr ⟨w, h_finite_95.mem_toFinset.mpr hw, rfl⟩
  have h_inj_168 : ∀ x ∈ h_finite_95.toFinset, ∀ y ∈ h_finite_95.toFinset,
      (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have h_inj_47 : ∀ x ∈ h_finite_10.toFinset, ∀ y ∈ h_finite_10.toFinset,
      (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hpS : finite_place_set_weight S = ∑ w ∈ S', Real.log (Ideal.absNorm w) := by
    rw [finite_place_set_weight, finsum_mem_eq_finite_toFinset_sum _ h_finite_95, hS', Finset.sum_image h_inj_168]
  have h_mem_2162 : finite_place_set_weight (exists_field_extension_of_integral L S) = ∑ P ∈ T, Real.log (Ideal.absNorm P) := by
    rw [finite_place_set_weight, finsum_mem_eq_finite_toFinset_sum _ h_finite_10, hT, Finset.sum_image h_inj_47]
  have h_loc_10126 : ∀ w ∈ S', (0 : ℝ) < Ideal.absNorm w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have h_lt_117 : ∀ P ∈ T, (0 : ℝ) < Ideal.absNorm P := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hdvd := absolute_value_of_dedekind.galois_prime_set_estimate hloc F L S' T hunr h_mem_894
  have height_ratio_le := map_dvd Ideal.absNorm hdvd
  rw [map_mul, absolute_value_of_dedekind.mapped_ideal_rank_formula, map_prod] at height_ratio_le
  have hn : 0 < finrank F L := finrank_pos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_mem_61 : (0 : ℝ) < ∏ w ∈ S', (Ideal.absNorm w : ℝ) := Finset.prod_pos h_loc_10126
  have h_mem_1129 : (0 : ℝ) < ∏ P ∈ T, (Ideal.absNorm P : ℝ) := Finset.prod_pos h_lt_117
  have hpos : (0 : ℝ) < (finrank F L : ℝ) ^ finrank ℚ L *
      (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L :=
    mul_pos (pow_pos hn' _) (pow_pos h_mem_61 _)
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ∏ P ∈ T, (Ideal.absNorm P : ℝ) ≤
      (finrank F L : ℝ) ^ finrank ℚ L * (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) height_ratio_le
    exact_mod_cast this
  have key := Real.log_le_log (mul_pos hD h_mem_1129) hle
  rw [Real.log_mul hD.ne' h_mem_1129.ne', Real.log_prod (fun P hP ↦ (h_lt_117 P hP).ne'),
    Real.log_mul (pow_pos hn' _).ne' (pow_pos h_mem_61 _).ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun w hw ↦ (h_loc_10126 w hw).ne')] at key
  have h_loc_3154 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hDF : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_loc_16514 : |(NumberField.discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
        |(NumberField.discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_loc_3154]
    push_cast
    ring
  have h_loc_8655 : Real.log |(NumberField.discr L : ℝ)| =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) +
        finrank F L * Real.log |(NumberField.discr F : ℝ)| := by
    rw [h_loc_16514, Real.log_mul hD.ne' (pow_pos hDF _).ne', Real.log_pow]
  rw [h_loc_8655, hpS, h_mem_2162]
  linarith

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
